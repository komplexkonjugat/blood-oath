import Oath.BIR.CFG

/- Independent reader for a deliberately narrow BIR v31 profile. One
   Report entry, no imports, heap, services, effects, projections or calls.
   The input is a list of octets so that the *wire decode itself* can be
   reduced by the kernel on literal envelopes. No Blood decoder is involved. -/
namespace Oath.BIR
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

def node : Read Ty := do
  match ← byte with
  | 0 => return .unit
  | 1 => return .bool
  | 2 => scalar
  | _ => failure

def index (xs : List α) : Read α := do
  let some x := xs[← uint]? | failure
  return x

-- No borrowed registers, RC flags, dead uses, or unused definitions.
-- Expand only a bounded canonical RLE and check the slot facts at *every*
-- incoming edge. A store initializes a slot and TakeSlot empties it.
structure Ownership where
  initialized : List Bool
  changes : List (Option (Nat × Bool))

def ownership (ns : Nat) : Read Ownership := do
  expect 0
  let codes ← vec ns (uint (4*ns))
  let mut states := []
  let mut prev := 3
  for c in codes do
    let tag := c % 4
    let n := c / 4 + 1
    guard (tag < 2 ∧ tag ≠ prev ∧ states.length + n ≤ ns)
    states := states ++ List.replicate n (tag == 1)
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

def literal : Read (Ty × Nat) := do
  match ← byte with
  | 0 => return (.unit,0)
  | 1 => return (.bool,← uint 1)
  | 2 =>
    let t ← scalar
    let v ← uint (2^t.bits-1)
    -- This profile uses unary small constants in the bridge.
    guard (v ≤ 64)
    return (t,v)
  | _ => failure

def binary : Read (Bin × Bool) := do
  match ← byte with
  | 0 => return (.add,false)
  | 1 => return (.sub,false)
  | 2 => return (.mul,false)
  | 3 => return (.div,false)
  | 21 => return (.eq,false)
  | 23 => return (.lt,false)
  | 24 => return (.le,false)
  | 25 => return (.gt,false)
  | 26 => return (.ge,false)
  | 27 => return (.add,true)
  | 28 => return (.sub,true)
  | 29 => return (.mul,true)
  | 30 => return (.div,true)
  | _ => failure

def instrChange : Instr → Option (Nat × Bool)
  | .copy (.slot i) _ _ => some (i,true)
  | .copy _ (.slot i) true => some (i,false)
  | _ => none

-- Solved frames require an ownership operation for every Copy, LoadPlace
-- and TakeSlot. Check both endpoints against the instruction below.
def transfer : Read (Nat × Loc × Bool) := do
  let tag ← byte
  let d ← uint
  match tag with
  | 1 | 2 =>
    expect 0 -- Root
    let s ← uint
    expect 0 -- no projections
    return (d,.slot s,tag == 1)
  | 3 =>
    expect 0 -- CopyReg with Inspect on a plain register
    return (d,.reg (← uint),false)
  | _ => failure

def operation (l : Layout) : Read Instr := do
  let own ← opt transfer
  let site ← opt uint
  let code ← byte
  if code = 3 then
    let d ← uint
    let s ← uint
    guard (own = some (d,.reg s,false))
    guard (l.regs[d]?.isSome ∧ l.regs[d]? = l.regs[s]?)
    return .copy (.reg d) (.reg s) false
  if code = 34 ∨ code = 37 then
    let d ← uint
    let s ← uint
    if code = 34 then expect 0
    guard (own = some (d,.slot s,code == 37))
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
    -- Signed subtraction could leave the nonnegative profile without
    -- trapping. All the other accepted operations preserve it on success.
    guard (t.width ≥ 8 ∧ (t ≠ .i64 ∨ op ≠ .sub))
    let dest := match op with | .eq | .lt | .le | .gt | .ge => Ty.bool | _ => t
    guard (l.regs[d]? = some dest ∧ l.regs[x]? = some t ∧ l.regs[y]? = some t)
    return .binary d t op inf x y site
  | 6 =>
    let d ← uint
    let a ← index l.types
    let b ← index l.types
    expect 1 -- IntExtendUnsigned
    let x ← uint
    guard (8 ≤ a.width ∧ a.width < b.width ∧ b ≠ .i64)
    guard (l.regs[d]? = some b ∧ l.regs[x]? = some a)
    return .extend d x a b
  | 35 =>
    let s ← uint
    expect 0
    let x ← uint
    guard (l.slots[s]?.isSome ∧ l.slots[s]? = l.regs[x]?)
    return .copy (.slot s) (.reg x) false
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
    | 4 => return .trap .requiresClause i
    | 5 => return .trap .ensuresClause i
    | _ => failure
  | _ => failure

-- Overwriting an initialized slot need not produce a state change.
-- Compute the post-state from the instruction in either encoding.
def slotChanges : List Bool → List (Instr × Option (Nat × Bool)) → Bool
  | _, [] => true
  | init, (op,c) :: xs =>
    match instrChange op with
    | none => c.isNone && slotChanges init xs
    | some (s,b) =>
      (c == some (s,b) || (c.isNone && init[s]? == some b)) &&
        slotChanges (init.set s b) xs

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
  | .copy (.reg d) .. | .const d .. | .binary d .. | .extend d .. => some d
  | _ => none

def update (live : List Loc) (op : Instr) : Option (List Loc) := do
  match op with
  | .copy d s take =>
    guard (s ∈ live)
    -- Overwriting a slot cannot leave a second copy live after a take.
    return (if take then live.erase s else live).insert d
  | .extend d x .. =>
    guard (.reg x ∈ live)
    return .reg d :: live
  | .binary d _ _ _ a b _ =>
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
    guard (o.initialized.zipIdx.all fun (b,j) => b == live.contains (.slot j))
    if i ∈ path then
      -- Check ownership on the back-edge too, before cutting the walk.
      let prev ← path.head?
      walk blocks os fuel rest seen (back.insert (prev,i))
    else
      let next ← ops.foldlM update live
      let todo := (CFG.successors ops).map fun j => Visit.mk j (i::path) next
      walk blocks os fuel (todo ++ rest) (seen.insert i) back

def functionBody (types : List Ty) (strings : List (List Nat)) (target : List Nat) : Read Program := do
  expect 178
  expect 1
  let nr ← uint 256
  zeros (2*nr)
  let ns ← uint 64
  zeros (2*ns)
  let os ← vec 64 (ownership ns)
  guard (!os.isEmpty)
  zeros 7 -- def 0; default inline, budget, overflow
  let np ← uint 2
  guard (0 < np ∧ np ≤ ns)
  let args ← (List.range np).mapM fun i => do
    let name ← text
    guard ((← uint) = i)
    let t ← index types
    guard (t.width ≥ 8)
    expect 0
    return (name,t)
  guard ((args.map fun a => a.2.width).sum ≤ 64)
  let result ← index types
  guard (result.width ≥ 8)
  guard ((← uint) = ns)
  let slots ← (List.range ns).mapM fun i => do
    guard ((← uint) = i)
    let name ← text
    let t ← index types
    let kind ← byte
    let localId ← opt uint
    match args[i]? with
    | some a => guard (a = (name,t) ∧ kind = 2 ∧ localId = some i)
    | none => guard ((kind = 0 ∧ (localId.isNone ∨ localId = some i)) ∨
                     (kind = 1 ∧ localId.isNone))
    zeros 2
    return t
  guard ((← uint) = nr)
  let regs ← many nr (index types)
  let layout : Layout := ⟨types,regs,slots,result,os.length⟩
  guard ((← uint) = os.length)
  let blocks ← os.zipIdx.mapM fun (o,i) => block layout i o
  zeros 6 -- arena, fails, wired, needs, caps, muts
  let exported ← opt text
  guard (strings = (exported.toList ++ [target]).eraseDups)
  expect 255
  zeros 2
  expect 1 -- BirFrames
  guard ((← uint) = ns)
  zeros ns
  guard ((← uint) = nr)
  zeros nr
  zeros 4
  guard ((← uint) = os.length)
  blocks.forM effects
  guard (blocks.flatten.filterMap writeReg).Nodup
  let some back := walk blocks os 256 [⟨0,[],(List.range np).map Loc.slot⟩] [] [] | failure
  let some plan := CFG.validate blocks slots np back | failure
  return ⟨[],args.map Prod.snd,result,blocks,plan⟩

def envelope : Read Program := do
  [66,73,82,1,31].forM expect
  let target ← text
  expect 1 -- Report
  zeros 5 -- capacity, bounds, entry, arena, process
  let strings ← vec 2 text -- optional export name, then the platform
  expect 1
  expect 0 -- sole Callee symbol
  let _ ← many 4 (uint 0xffffffffffffffff)
  let types ← vec 7 node
  guard types.Nodup
  zeros 7 -- no baked constants, structs, enums or const definitions
  expect 1
  expect 0
  expect 1
  let len ← uint 65536
  let bytes ← get
  let some (p,[]) := (functionBody types strings target).run (bytes.take len) | failure
  set (bytes.drop len)
  expect 0 -- services
  expect 1
  expect 0
  let name ← text
  zeros 2 -- runtime, library
  return { p with name }

end Wire

def decode (bytes : List Nat) : Option Program := do
  guard (bytes.length ≤ 65536)
  let (p,[]) ← Wire.envelope.run bytes | none
  return p

end Oath.BIR
