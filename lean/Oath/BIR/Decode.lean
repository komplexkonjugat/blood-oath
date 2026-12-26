import Oath.BIR.CFG

/- Independent reader for a deliberately narrow BIR v31 profile. One
   Report entry, closed pure direct calls, integer words and i64 pairs.
   SliceDecode also uses the frame reader with the Library profile.
   The input is a list of octets so that the *wire decode itself* can be
   reduced by the kernel on literal envelopes. No Blood decoder is involved. -/
namespace Oath.BIR

def Ty.isView : Ty → Bool
  | .view _ => true
  | _ => false

def Ty.isBytes : Ty → Bool
  | .bytes _ => true
  | _ => false

namespace Wire

abbrev Read := StateT (List Nat) Option

def byte : Read Nat
  | b :: bs => if b < 256 then some (b,bs) else none
  | [] => none

def expect (v : Nat) : Read Unit := do guard ((← byte) = v)

-- bind.Pack: u8 is raw, u32/u64 are minimal unsigned LEB128.
def packed : Nat → Read Nat
  | 0 => failure
  | k+1 => do
    let b ← byte
    if b < 128 then return b
    let n ← packed k
    guard (n ≠ 0)
    return b - 128 + 128*n

def uint (limit : Nat := 0xffffffff) : Read Nat := do
  let n ← packed 10
  guard (n ≤ limit)
  return n

def idBelow (n : Nat) : Read Nat := do
  let i ← uint
  guard (i < n)
  return i

def opt (r : Read α) : Read (Option α) := do
  match ← byte with
  | 0 => return none
  | 1 => return some (← r)
  | _ => failure

def many (n : Nat) (r : Read α) : Read (List α) :=
  (List.range n).mapM fun _ => r

def vec (limit : Nat) (r : Read α) : Read (List α) := do many (← uint limit) r

def zeros (n : Nat) : Read Unit := do
  let _ ← many n (expect 0)

def text : Read (List Nat) := do
  let cs ← vec 128 byte
  guard (!cs.isEmpty && cs.all (fun c => 32 ≤ c && c < 127))
  return cs

def scalar : Read Ty := do
  match ← byte with
  | 0 => return .u8
  | 1 => return .u16
  | 2 => return .u32
  | 3 => return .u64
  | 7 => return .i64
  | _ => failure

def node (prior : List Ty) : Read Ty := do
  match ← byte with
  | 0 => return .unit
  | 1 => return .bool
  | 2 => scalar
  | 5 =>
    expect 2
    guard (prior[← uint]? = some .i64)
    guard (prior[← uint]? = some .i64)
    return .pair
  | 6 =>
    guard (prior[← uint]? = some .u8)
    return .bytes (← uint 1048576)
  | _ => failure

def index (xs : List α) : Read α := do
  let some x := xs[← uint]? | failure
  return x

-- No borrowed registers, RC flags, dead uses, or unused definitions.
-- Expand only a bounded canonical RLE and check the slot facts at *every*
-- incoming edge. A store initializes a slot and TakeSlot empties it.
structure Ownership where
  initialized : List (Option Bool) -- none is Maybe, never readable
  changes : List (Option (Nat × Bool))

def ownership (ns : Nat) : Read Ownership := do
  expect 0
  let codes ← vec ns (uint (4*ns))
  let mut states := []
  let mut prev := 3
  for c in codes do
    let tag := c % 4
    let n := c / 4 + 1
    guard (tag < 3 ∧ tag ≠ prev ∧ states.length + n ≤ ns)
    states := states ++ List.replicate n (if tag = 2 then none else some (tag == 1))
    prev := tag
  guard (states.length = ns)
  let changes ← vec 128 do
    zeros 3
    opt do
      let slot ← idBelow ns
      let v ← uint 1
      return (slot,v == 1)
  return ⟨states,changes⟩

structure Layout where
  types : List Ty
  regs : List Ty
  slots : List Ty
  result : Ty
  count : Nat
  library : Bool

def literal : Read (Ty × Nat) := do
  match ← byte with
  | 0 => return (.unit,0)
  | 1 => return (.bool,← uint 1)
  | 2 =>
    let t ← scalar
    let v ← uint (2^t.bits-1)
    return (t,v)
  | _ => failure

def binary : Read (Bin × Bool) := do
  match ← byte with
  | 0 => return (.add,false)
  | 1 => return (.sub,false)
  | 2 => return (.mul,false)
  | 3 => return (.div,false)
  | 4 => return (.rem,false)
  | 9 => return (.bitAnd,false)
  | 10 => return (.bitOr,false)
  | 12 => return (.shl,false)
  | 13 => return (.shr,false)
  | 21 => return (.eq,false)
  | 22 => return (.ne,false)
  | 23 => return (.lt,false)
  | 24 => return (.le,false)
  | 25 => return (.gt,false)
  | 26 => return (.ge,false)
  | 27 => return (.add,true)
  | 28 => return (.sub,true)
  | 29 => return (.mul,true)
  | 30 => return (.div,true)
  | 31 => return (.rem,true)
  | 32 => return (.shl,true)
  | 33 => return (.shr,true)
  | _ => failure

def instrChange : Instr → Option (Nat × Bool)
  | .copy (.slot i) _ _ => some (i,true)
  | .copy _ (.slot i) true => some (i,false)
  | _ => none

-- Solved frames require an ownership operation for every Copy, LoadPlace
-- and TakeSlot. Check both endpoints against the instruction below.
inductive Projection where
  | field (high : Bool)
  | index (reg : Nat) (bounds : Bounds)
  deriving DecidableEq

def projection (l : Layout) : Read (Option Projection) := do
  match ← byte with
  | 0 => return none
  | 1 =>
    let tag ← byte
    if tag = 2 then
      let r ← uint
      guard (l.regs[r]? = some .u64 ∧ (← index l.types) = (if l.library then .u32 else .u8))
      let b ← match ← byte with
        | 0 => pure Bounds.checked
        | 1 => pure Bounds.proved
        | 2 => do pure (Bounds.indexMax (← uint 0xffffffffffffffff))
        | _ => failure
      return some (.index r b)
    guard (!l.library ∧ tag = 1) -- Field
    let j ← uint 1
    guard ((← index l.types) = .i64)
    return some (.field (j == 1))
  | _ => failure

def transfer (l : Layout) : Read (Nat × Loc × Bool × Option Projection) := do
  let tag ← byte
  let d ← uint
  match tag with
  | 1 | 2 =>
    expect 0 -- Root
    let s ← uint
    return (d,.slot s,tag == 1,← projection l)
  | 3 =>
    expect 0 -- CopyReg with Inspect on a plain register
    return (d,.reg (← uint),false,none)
  | _ => failure

def operation (l : Layout) : Read Instr := do
  let own ← opt (transfer l)
  let site ← opt uint
  let code ← byte
  if code = 3 then
    let d ← uint
    let s ← uint
    guard (own = some (d,.reg s,false,none))
    guard (l.regs[d]?.isSome ∧ l.regs[d]? = l.regs[s]?)
    guard (!(l.regs[d]?.any Ty.isView) && !(l.regs[d]?.any Ty.isBytes))
    return .copy (.reg d) (.reg s) false
  if code = 34 ∨ code = 37 then
    let d ← uint
    let s ← uint
    let part ← if code = 34 then projection l else pure none
    guard (own = some (d,.slot s,code == 37,part))
    if let some (.index r b) := part then
      if !l.library then
        guard (l.slots[s]?.any Ty.isBytes ∧ l.regs[d]? = some .u8)
        return .memory (.load d s r b site)
      guard (l.slots[s]?.any Ty.isView ∧ l.regs[d]? = some .u32)
      return .access (.index d s r b site)
    if let some (.field high) := part then
      guard (l.slots[s]? = some .pair ∧ l.regs[d]? = some .i64)
      return .project d s high
    guard (!(l.slots[s]?.any Ty.isView) && !(l.slots[s]?.any Ty.isBytes))
    guard (l.regs[d]?.isSome ∧ l.regs[d]? = l.slots[s]?)
    return .copy (.reg d) (.slot s) (code == 37)
  guard own.isNone
  match code with
  | 0 =>
    let d ← uint
    let (t,v) ← literal
    guard (l.regs[d]? = some t)
    return .const d t v
  | 5 =>
    let d ← uint
    let t ← index l.types
    let (op,inf) ← binary
    let x ← uint
    let y ← uint
    guard (t.width ≥ 8)
    if op matches .bitAnd | .bitOr | .shl | .shr then
      guard (!l.library ∧ t ≠ .i64)
    let dest := match op with | .eq | .ne | .lt | .le | .gt | .ge => Ty.bool | _ => t
    guard (l.regs[d]? = some dest ∧ l.regs[x]? = some t ∧ l.regs[y]? = some t)
    return .binary d t op inf x y site
  | 6 =>
    let d ← uint
    let a ← index l.types
    let b ← index l.types
    let kind ← byte
    let x ← uint
    guard (l.regs[d]? = some b ∧ l.regs[x]? = some a)
    if kind == 2 then
      if l.library then
        guard (a = .u64 ∧ b = .u32)
        return .access (.trunc d x)
      guard (b.width ≥ 8 ∧ b.width < a.width ∧ b ≠ .i64)
      return .trunc d x a b
    if kind == 9 && a == .u64 && b == .i64 then
      guard (!l.library)
      return .toSigned d x site
    guard ((kind = 1 ∧ 8 ≤ a.width ∧ a.width < b.width) ∨
      (kind = 9 ∧ a = .i64 ∧ b = .u64))
    return .extend d x a b
  | 25 =>
    let d ← uint
    guard ((← index l.types) = .pair ∧ l.regs[d]? = some .pair)
    expect 2
    let a ← uint
    let b ← uint
    guard (l.regs[a]? = some .i64 ∧ l.regs[b]? = some .i64)
    return .tuple d a b
  | 26 =>
    let d ← uint
    guard ((← index l.types) = .u8)
    let n ← uint 1048576
    let src ← uint
    guard (l.regs[src]? = some .u8 ∧ l.regs[d]? = some (.bytes n))
    return .memory (.fill d n src)
  | 35 =>
    let s ← uint
    let part ← projection l
    let x ← uint
    if let some (.index r b) := part then
      guard (l.slots[s]?.any Ty.isBytes ∧ l.regs[x]? = some .u8)
      return .memory (.store s r x b site)
    guard part.isNone
    guard (l.slots[s]?.isSome ∧ l.slots[s]? = l.regs[x]?)
    guard (!(l.slots[s]?.any Ty.isView))
    return .copy (.slot s) (.reg x) false
  | 64 =>
    guard l.library
    let d ← uint
    let s ← uint
    expect 0
    guard (l.regs[d]? = some .u64 ∧ l.slots[s]? = some (.view none))
    return .access (.length d s)
  | 69 =>
    let d ← idBelow l.regs.length
    let callee ← uint
    if l.library then
      expect 2
      let arg := do
        expect 0
        let r ← uint
        guard (l.regs[r]? = some .u32)
        expect 0
        pure r
      let a ← arg
      let b ← arg
      guard (l.regs[d]? = some .u32)
      return .access (.call d callee a b site)
    expect 1 -- one ByValue, Read argument
    expect 0
    let x ← idBelow l.regs.length
    expect 0
    return .call d callee x site
  | _ => failure

def terminator (l : Layout) : Read Instr := do
  match ← byte with
  | 0 => return .jump (← idBelow l.count)
  | 1 =>
    let c ← uint
    guard (l.regs[c]? = some .bool)
    let y ← idBelow l.count
    let n ← idBelow l.count
    let _ ← opt (many 2 uint)
    return .branch c y n
  | 3 =>
    let x ← uint
    guard (l.regs[x]? = some l.result)
    let _ ← opt uint
    return .ret x
  | 4 =>
    let k ← byte
    let i ← opt uint
    match k with
    | 0 => return .trap .overflow i
    | 1 => return .trap .divisionByZero i
    | 2 => guard (!l.library); return .trap .shiftOutOfBounds i
    | 3 => guard (l.types.any Ty.isBytes); return .trap .bounds i
    | 4 => return .trap .requiresClause i
    | 5 => return .trap .ensuresClause i
    | _ => failure
  | _ => failure

-- Overwriting an initialized slot need not produce a state change.
-- Compute the post-state from the instruction in either encoding.
def slotChanges : List (Option Bool) → List (Instr × Option (Nat × Bool)) → Bool
  | _, [] => true
  | init, (op,c) :: xs =>
    match instrChange op with
    | none => c.isNone && slotChanges init xs
    | some (s,b) =>
      (c == some (s,b) || (c.isNone && init[s]? == some (some b))) &&
        slotChanges (init.set s (some b)) xs

-- A body-local temporary may be live on the latch and dead at first
-- entry. Recompute the join from scratch instead of accepting arbitrary
-- Maybe annotations. In a finite CFG a last store or take
-- reaches every possible destination along a simple path.
def checkJoins (blocks : List (List Instr)) (os : List Ownership) (ns np : Nat) : Bool := Id.run do
  if !os.any (fun o => o.initialized.any Option.isNone) then return true
  let init := (List.range ns).map fun i => some (decide (i < np))
  let mut known := (List.replicate blocks.length none).set 0 (some init)
  let join := fun (a b : List (Option Bool)) => a.zipWith (fun x y => if x = y then x else none) b
  for _ in [:2*blocks.length+1] do
    let before := known
    for (ops,i) in blocks.zipIdx do
      if let some start := known[i]?.join then
        let out := (ops.filterMap instrChange).foldl (fun s (j,b) => s.set j (some b)) start
        for j in CFG.successors ops do
          known := known.set j (some ((known[j]?.join.map (join out)).getD out))
    if before == known then return known == os.map (some ·.initialized)
  return false

def block (l : Layout) (i : Nat) (o : Ownership) : Read (List Instr) := do
  guard ((← uint) = i)
  let _ ← text
  guard ((← uint) = o.changes.length)
  let ops ← o.changes.mapM fun _ => do
    let ins ← operation l
    zeros 2 -- body_start, body_len
    return ins
  guard (slotChanges o.initialized (ops.zip o.changes))
  let endOp ← terminator l
  let _ ← opt uint -- diagnostic origin, never a hint about the CFG
  return ops ++ [endOp]

def effects (ops : List Instr) : Read Unit := do
  guard ((← uint) + 1 = ops.length)
  zeros (2*(ops.length-1))
  match ops.getLast? with
  | some (.ret r) => expect 1; expect 0; guard ((← uint) = r)
  | _ => expect 0
  let edges := match ops.getLast? with | some (.branch ..) => 2 | _ => 1
  expect edges
  zeros edges

def writeReg : Instr → Option Nat
  | .copy (.reg d) .. | .const d .. | .binary d .. | .extend d .. | .trunc d .. | .toSigned d ..
  | .tuple d .. | .project d .. | .call d .. => some d
  | .memory (.fill d ..) | .memory (.load d ..) => some d
  | .access (.length d ..) | .access (.index d ..)
  | .access (.trunc d ..) | .access (.call d ..) => some d
  | _ => none

def update (live : List Loc) (op : Instr) : Option (List Loc) := do
  match op with
  | .copy d s take =>
    guard (s ∈ live)
    -- Overwriting a slot cannot leave a second copy live after a take.
    return (if take then live.erase s else live).insert d
  | .extend d x .. | .trunc d x .. | .toSigned d x _ | .call d _ x _ | .access (.trunc d x) | .memory (.fill d _ x) =>
    guard (.reg x ∈ live)
    return .reg d :: live
  | .access (.index d s i ..) | .memory (.load d s i ..) =>
    guard (.slot s ∈ live ∧ .reg i ∈ live)
    return .reg d :: live
  | .memory (.store s i x ..) =>
    guard (.slot s ∈ live ∧ .reg i ∈ live ∧ .reg x ∈ live)
    return live
  | .project d s _ | .access (.length d s) =>
    guard (.slot s ∈ live)
    return .reg d :: live
  | .binary d _ _ _ a b _ | .tuple d a b | .access (.call d _ a b _) =>
    guard (.reg a ∈ live ∧ .reg b ∈ live)
    return .reg d :: live
  | .const d .. => return .reg d :: live
  | .branch c .. | .ret c => guard (.reg c ∈ live); return live
  | _ => return live

-- DFS checks both arms, including infeasible ones, and all incoming
-- environments at joins. The bound is on the expanded walk, not just
-- the number of blocks. Backward-numbered edges need not be back-edges.
structure Visit where
  id : Nat
  path : List Nat
  live : List Loc

def walk (blocks : List (List Instr)) (os : List Ownership) :
    Nat → List Visit → List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, [], seen, back => do
    guard (seen.length = blocks.length)
    return back
  | 0, _ :: _, _, _ => none
  | fuel+1, ⟨i,path,live⟩ :: rest, seen, back => do
    let ops ← blocks[i]?
    let o ← os[i]?
    guard (o.initialized.zipIdx.all fun (b,j) => b.all (· == live.contains (.slot j)))
    if i ∈ path then
      -- Check ownership on the back-edge too, before cutting the walk.
      let prev ← path.head?
      walk blocks os fuel rest seen (back.insert (prev,i))
    else
      let definite := live.filter fun
        | .slot j => o.initialized[j]? == some (some true)
        | .reg _ => true
      let next ← ops.foldlM update definite
      let todo := (CFG.successors ops).map fun j => Visit.mk j (i::path) next
      walk blocks os fuel (todo ++ rest) (seen.insert i) back

structure Body where
  fn : Function
  regs : List Ty
  plans : List Plan
  exported : Option (List Nat)

def targets (blocks : List (List Instr)) :=
  (blocks.flatten.filterMap fun
    | .call _ j .. | .access (.call _ j ..) => some j
    | _ => none).eraseDups

def functionBody (types : List Ty) (id : Nat) (library := false) : Read Body := do
  expect 178
  expect 1
  let nr ← uint 256
  zeros (2*nr)
  let ns ← uint 64
  zeros (2*ns)
  let os ← vec 64 (ownership ns)
  guard (!os.isEmpty)
  guard ((← uint) = id)
  zeros 6 -- default inline, budget, overflow
  let np ← uint (if library then ns else 2)
  guard (0 < np ∧ np ≤ ns)
  let args ← (List.range np).mapM fun i => do
    let name ← text
    guard ((← uint) = i)
    let t ← index types
    guard (t.width ≥ 8 ∨ (library ∧ t.isView))
    expect 0
    return (name,t)
  guard (library ∨ (args.map fun a => a.2.width).sum ≤ 64)
  let result ← index types
  guard (result.width ≥ 8 ∨ (id ≠ 0 ∧ result = .pair))
  guard ((← uint) = ns)
  let mut slots := []
  let mut localId := 0
  for i in [:ns] do
    guard ((← uint) = i)
    let name ← text
    let t ← index types
    let kind ← byte
    let source ← opt uint
    if source.isSome then
      guard (source = some localId)
      localId := localId + 1
    match args[i]? with
    | some a => guard (a = (name,t) ∧ kind = (if t.isView then 4 else 2) ∧ source = some i)
    | none => guard (!t.isView ∧ (kind = 0 ∨ (kind = 1 ∧ source.isNone)))
    zeros 2
    slots := slots ++ [t]
  guard ((← uint) = nr)
  let regs ← many nr (index types)
  let layout : Layout := ⟨types,regs,slots,result,os.length,library⟩
  guard ((← uint) = os.length)
  let blocks ← os.zipIdx.mapM fun (o,i) => block layout i o
  zeros 5 -- arena, fails, wired, needs, caps
  -- There must be exactly one empty mut row per direct callee.
  let rows ← vec 32 do
    let j ← uint
    expect 0
    return j
  -- The rows are strictly ordered and cover each distinct target once.
  -- Check directly so multi-callee bodies also reduce in the kernel.
  let js := targets blocks
  guard (rows.length = js.length ∧ rows.Pairwise (· < ·) ∧ rows.all js.contains)
  let exported ← opt text
  guard (id = 0 ∨ exported.isNone)
  expect 255
  zeros 2
  expect 1 -- BirFrames
  guard ((← uint) = ns)
  zeros ns
  guard ((← uint) = nr)
  zeros nr
  -- The loan count is diagnostic for this read-only fragment. There are
  -- no borrowed registers, flags, pairs, tokens or effectful uses.
  if library then
    let _ ← uint (blocks.flatten.length + ns)
  else expect 0
  zeros 3
  guard ((← uint) = os.length)
  blocks.forM effects
  let written := blocks.flatten.filterMap writeReg
  -- SliceLen lowering may reserve an unused view-typed register. No
  -- instruction may define it; walk checks every use against live defs.
  guard (written.Nodup ∧ (!library || written.all fun i => !(regs[i]?.any Ty.isView)))
  if types.any Ty.isBytes then
    guard (js.isEmpty ∧ .pair ∉ types)
    guard (blocks.flatten.any fun | .memory (.fill ..) => true | _ => false)
    let placed := blocks.flatten.filterMap fun
      | .copy (.slot _) (.reg r) _ => if regs[r]?.any Ty.isBytes then some r else none
      | _ => none
    guard placed.Nodup
  guard (checkJoins blocks os ns np)
  let some back := walk blocks os 256 [⟨0,[],(List.range np).map Loc.slot⟩] [] [] | failure
  guard (!library || back.length ≤ 1)
  let some plans := CFG.plans blocks slots np back | failure
  return ⟨⟨args.map Prod.snd,result,blocks⟩,regs,plans,exported⟩

-- Resolve calls only after reading all signatures. Remove the single
-- allowed self edge; all remaining edges must form a reachable DAG.
def link (bodies : List Body) (name : List Nat) : Option Program := do
  let head ← bodies.head?
  let mut recursive := none
  let mut edges := []
  for (body,i) in bodies.zipIdx do
    guard (bodies.length = 1 ∨ body.plans.isEmpty)
    for ins in body.fn.blocks.flatten do
      if let .call dst j arg _ := ins then
        let callee ← bodies[j]?
        guard (callee.fn.params = [← body.regs[arg]?] ∧ body.regs[dst]? = some callee.fn.result)
    let js := targets body.fn.blocks
    if i ∈ js then
      guard (recursive.isNone ∧ body.plans.isEmpty)
      recursive := some i
    edges := edges ++ [js.erase i]
  let mut reached := [0]
  let mut done := []
  for _ in [:bodies.length] do
    reached := (reached ++ reached.flatMap (fun i => edges[i]?.getD [])).eraseDups
    let i ← (List.range bodies.length).find? fun i =>
      !done.contains i && (edges[i]?.getD []).all (done.contains ·)
    done := i :: done
  guard (reached.length = bodies.length)
  return ⟨name,head.fn.params,head.fn.result,head.fn.blocks,head.plans,bodies.tail.map (·.fn),recursive⟩

def envelope : Read Program := do
  [66,73,82,1,31].forM expect
  let target ← text
  expect 1 -- Report
  zeros 5 -- capacity, bounds, entry, arena, process
  let strings ← vec 2 text -- optional export name, then the platform
  let count ← uint 32
  guard (count > 0)
  let symbols ← many count do
    expect 0 -- Callee
    many 4 (uint 0xffffffffffffffff)
  guard symbols.Nodup
  let nt ← uint 8
  let mut types := []
  for _ in [:nt] do types := types ++ [← node types]
  guard types.Nodup
  guard (!(types.any Ty.isBytes) || count == 1)
  zeros 7 -- no baked constants, structs, enums or const definitions
  let ids := List.range count
  guard ((← vec 32 uint) = ids)
  guard ((← uint) = count)
  let bodies ← ids.mapM fun i => do
    let len ← uint 65536
    let bytes ← get
    let some (f,[]) := (functionBody types i).run (bytes.take len) | failure
    set (bytes.drop len)
    return f
  guard (strings = (bodies.filterMap (·.exported) ++ [target]).eraseDups)
  expect 0 -- services
  guard ((← uint) = count)
  let names ← ids.mapM fun i => do
    guard ((← uint) = i)
    text
  guard names.Nodup
  zeros 2 -- runtime, library
  let some p := link bodies (names.head?.getD []) | failure
  -- Report literals above 64 require binary quotation. Inspect the
  -- entire linked program, including any inlined helpers.
  guard (p.result == .i64 || p.owned || p.wordOps || !p.wide)
  return p

end Wire

def decode (bytes : List Nat) : Option Program := do
  guard (bytes.length ≤ 65536)
  let (p,[]) ← Wire.envelope.run bytes | none
  return p

end Oath.BIR
