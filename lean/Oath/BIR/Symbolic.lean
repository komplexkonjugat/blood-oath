import Oath.BIR.Machine

/- Independently reconstruct the Run tree. An arithmetic instruction
   generates a guard even if the linked opcode asserts its proof. We do
   not read symbolic expressions, paths or guard sites from the producer. -/
namespace Oath.BIR

mutual
inductive Expr where
  | input (i : Nat)
  | field (slot : Nat)
  | lit (n : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | div (x : Expr) (pred : Nat) -- the constant divisor is pred+1
  | rem (x d : Expr)
  | half (x : Expr)
  | narrow (width : Nat) (x : Expr)
  | zip (useOr : Bool) (width : Nat) (x y : Expr)
  | shl (width : Nat) (x k : Expr)
  | shr (x k : Expr)
  | get (a : ByteExpr) (i : Expr)
  deriving Repr, DecidableEq

inductive ByteExpr where
  | buffer (slot : Nat)
  | fill (v : Expr)
  | put (a : ByteExpr) (i v : Expr)
  deriving Repr, DecidableEq
end

inductive Test where
  | lit (b : Bool)
  | flag (slot : Nat)
  | eq (x y : Expr)
  | ne (x y : Expr)
  | le (x y : Expr)
  | lt (x y : Expr)
  | fits (t : Ty) (x : Expr)
  | both (a b : Test)
  deriving Repr, DecidableEq

inductive Cell where
  | num (e : Expr)
  | bit (b : Test)
  | bytes (size : Nat) (a : ByteExpr)
  deriving Repr, DecidableEq

abbrev Transfer := List (Nat × Cell)
abbrev Fields := List (Nat × FieldTy)

def Cell.field : Cell → FieldTy
  | .bit _ => .bit
  | .num _ => .num
  | .bytes n _ => .bytes n

def schema (xs : Transfer) : Fields := xs.map fun (i,c) => (i,c.field)

inductive Tree where
  | returned (x : Expr)
  | resume (xs : Transfer)
  | denied
  | fault
  | guard (c : Test) (body : Tree)
  | branch (c : Test) (yes no : Tree)
  deriving Repr, DecidableEq

-- This is exactly as much information as the two flags and a value
-- in the mathematical library can carry. The machine retains fault kinds.
inductive Result where
  | returned (n : Nat)
  | denied
  | fault
  deriving Repr, DecidableEq

def Outcome.observe : Outcome → Result
  | .normal n => .returned n
  | .denied => .denied
  | _ => .fault

-- External inputs and the three sorts of header variables are disjoint.
-- Values in a transfer are evaluated simultaneously in the old state.
structure Contents where
  num : Nat := 0
  bit : Bool := false
  bytes : Nat → Nat := fun _ => 0

abbrev Values := Nat → Contents
def emptyValues : Values := fun _ => {}

mutual
def Expr.atState (x : Nat → Nat) (s : Values) : Expr → Nat
  | .input i => x i
  | .field i => (s i).num
  | .lit n => n
  | .add a b => a.atState x s + b.atState x s
  | .sub a b => a.atState x s - b.atState x s
  | .mul a b => a.atState x s * b.atState x s
  | .div a d => a.atState x s / (d+1)
  | .rem a d =>
    let b := d.atState x s
    if b = 0 then 0 else a.atState x s % b
  | .half a => a.atState x s / 2
  | .narrow w a => a.atState x s % 2^w
  | .zip useOr w a b =>
    let m := a.atState x s
    let n := b.atState x s
    (if useOr then m ||| n else m &&& n) % 2^w
  | .shl w a b => (a.atState x s * 2^(b.atState x s)) % 2^w
  | .shr a b => a.atState x s / 2^(b.atState x s)
  | .get a i => a.atState x s (i.atState x s)

def ByteExpr.atState (x : Nat → Nat) (s : Values) : ByteExpr → Nat → Nat
  | .buffer i => (s i).bytes
  | .fill v => fun _ => v.atState x s
  | .put a i v => storeByte (a.atState x s) (i.atState x s) (v.atState x s)
end

def Test.atState (x : Nat → Nat) (s : Values) : Test → Bool
  | .lit b => b
  | .flag i => (s i).bit
  | .eq a b => decide (a.atState x s = b.atState x s)
  | .ne a b => !decide (a.atState x s = b.atState x s)
  | .le a b => decide (a.atState x s ≤ b.atState x s)
  | .lt a b => decide (a.atState x s < b.atState x s)
  | .fits t a => decide (a.atState x s < 2 ^ t.bits)
  | .both a b => a.atState x s && b.atState x s

def Cell.atState (x : Nat → Nat) (s : Values) : Cell → Value
  | .num a => .word (a.atState x s)
  | .bit b => .word (b.atState x s).toNat
  | .bytes n a => .bytes n (a.atState x s)

def Cell.value (x : Nat → Nat) (s : Values) : Cell → Contents
  | .num a => { num := a.atState x s }
  | .bit b => { bit := b.atState x s }
  | .bytes _ a => { bytes := a.atState x s }

def transfer (x : Nat → Nat) (s : Values) : Transfer → Values
  | [] => emptyValues
  | (i,c)::xs => fun j => if i = j then c.value x s else transfer x s xs j

def Tree.run (x : Nat → Nat) (s : Values) (k : Values → Result) : Tree → Result
  | .returned a => .returned (a.atState x s)
  | .resume xs => k (transfer x s xs)
  | .denied => .denied
  | .fault => .fault
  | .guard c t => if c.atState x s then t.run x s k else .fault
  | .branch c t f => if c.atState x s then t.run x s k else f.run x s k

def Tree.uniform (fields : Fields) : Tree → Bool
  | .resume xs => decide (schema xs = fields)
  | .guard _ t => t.uniform fields
  | .branch _ t f => t.uniform fields && f.uniform fields
  | _ => true

def Test.eval (x : Nat → Nat) := Test.atState x emptyValues
def Tree.eval (x : Nat → Nat) := Tree.run x emptyValues (fun _ => .fault)

def Tree.check (c : Option Test) (body : Tree) :=
  match c with | some b => guard b body | none => body

-- Only a syntactic Boolean literal selects an arm at reconstruction time.
def Tree.choose (c : Test) (yes no : Tree) :=
  match c with
  | .lit true => yes
  | .lit false => no
  | _ => branch c yes no

def Tree.stop (o : Outcome) :=
  match o with | .denied => denied | _ => fault

def calculate (t : Ty) (a b : Expr) : Bin → Option (Cell × Option Test)
  | .add => some (.num (.add a b),some (.fits t (.add a b)))
  | .sub =>
    let order := Test.le b a
    let ok := if t = .i64 then Test.both order (.fits t (.sub a b)) else order
    some (.num (.sub a b),some ok)
  | .mul => some (.num (.mul a b),some (.fits t (.mul a b)))
  | .div =>
    match b with
    | .lit (d+1) =>
      let q := if t ≠ .i64 ∧ d = 1 then Expr.half a else .div a d
      some (.num q,some (.lt (.lit 0) b))
    | _ => none
  | .rem => if b = .lit 0 then none else some (.num (.rem a b),some (.lt (.lit 0) b))
  | .bitAnd => some (.num (.zip false t.width a b),none)
  | .bitOr => some (.num (.zip true t.width a b),none)
  | .shl => some (.num (.shl t.width a b),some (.lt b (.lit t.width)))
  | .shr => some (.num (.shr a b),some (.lt b (.lit t.width)))
  | .eq => some (.bit (.eq a b),none)
  | .ne => some (.bit (.ne a b),none)
  | .lt => some (.bit (.lt a b),none)
  | .le => some (.bit (.le a b),none)
  | .gt => some (.bit (.lt b a),none)
  | .ge => some (.bit (.le b a),none)

-- Keep sharing in an untrusted register graph from producing an
-- exponentially large expression on export. Check before every extension.
mutual
def Expr.depth : Expr → Nat
  | .input _ | .field _ | .lit _ => 0
  | .half a | .div a _ | .narrow _ a => a.depth+1
  | .add a b | .sub a b | .mul a b | .rem a b | .zip _ _ a b | .shl _ a b | .shr a b =>
    max a.depth b.depth+1
  | .get a i => max a.depth i.depth+1

def ByteExpr.depth : ByteExpr → Nat
  | .buffer _ => 0
  | .fill v => v.depth+1
  | .put a i v => max a.depth (max i.depth v.depth)+1
end

def constant (t : Ty) (v : Nat) : Option Cell :=
  if t = .bool then
    match v with
    | 0 => some (.bit (.lit false))
    | 1 => some (.bit (.lit true))
    | _ => none
  else some (.num (.lit v))

structure Cut where
  plan : Plan
  fromBlock : Nat

def Plan.variable (i : Nat) : FieldTy → Cell
  | .num => .num (.field i)
  | .bit => .bit (.flag i)
  | .bytes n => .bytes n (.buffer i)

def Plan.abstractFrame (plan : Plan) : Frame Cell :=
  ⟨plan.header,0,fun
    | .reg _ => none
    | .slot i => if i ∈ plan.captures then some (.num (.input i))
                 else (plan.fields.lookup i).map (Plan.variable i)⟩

def collect (s : Frame Cell) : Fields → Option Transfer
  | [] => some []
  | (i,b)::fs => do
    let c ← s.get (.slot i)
    guard (c.field = b)
    return (i,c)::(← collect s fs)

def Cut.finish (edge : Cut) (s : Frame Cell) : Option Tree := do
  guard (s.block = edge.fromBlock)
  guard (edge.plan.captures.all fun i => decide (s.get (.slot i) = some (.num (.input i))))
  return .resume (← collect s edge.plan.fields)

-- A scalar walk never cuts a jump. In a loop both regions stop just
-- before the header and keep even syntactically constant branches.
def explore (p : Program) (mode : Mode) (cut : Option Cut) : Nat → Frame Cell → Option Tree
  | 0, _ => none
  | fuel+1, s => do
    match ← s.fetch p with
    | .const d t v => explore p mode cut fuel (s.write (.reg d) (← constant t v))
    | .copy d src take =>
      explore p mode cut fuel (s.write d (← s.get src) (if take then some src else none))
    | .extend d src _ _ => explore p mode cut fuel (s.write (.reg d) (← s.get (.reg src)))
    | .trunc d src _ t =>
      let .num a ← s.get (.reg src) | none
      guard (a.depth < 10)
      explore p mode cut fuel (s.write (.reg d) (.num (.narrow t.width a)))
    | .toSigned d src _ =>
      let .num a ← s.get (.reg src) | none
      return .guard (.fits .i64 a) (← explore p mode cut fuel (s.write (.reg d) (.num a)))
    | .binary d t op _ i j _ =>
      let .num a ← s.get (.reg i) | none
      let .num b ← s.get (.reg j) | none
      guard (max a.depth b.depth < 10)
      let (v,c) ← calculate t a b op
      return .check c (← explore p mode cut fuel (s.write (.reg d) v))
    | .jump j =>
      match cut with
      | some edge =>
        if j = edge.plan.header then edge.finish s
        else explore p mode cut fuel (s.goto j)
      | none => explore p mode cut fuel (s.goto j)
    | .branch i y n =>
      let .bit c ← s.get (.reg i) | none
      let yes ← explore p mode cut fuel (s.goto y)
      let no ← explore p mode cut fuel (s.goto n)
      return if cut.isSome then .branch c yes no else .choose c yes no
    | .ret r =>
      let .num a ← s.get (.reg r) | none
      return .returned a
    | .trap k i => return .stop (terminal mode 0 k i)
    | .tuple .. | .project .. | .call .. | .access _ | .memory _ => none

def trace (p : Program) (mode : Mode) := explore p mode none

def reconstruct (p : Program) (mode : Mode) : Option Tree := do
  guard p.loop.isNone
  trace p mode 128 (initial p fun i => .num (.input i))

namespace Loop

structure Body where
  fields : Fields
  initial : Tree
  visit : Tree
  deriving Repr, DecidableEq

def recover (p : Program) (mode : Mode) : Option Body := do
  let plan ← p.loop
  let initial ← explore p mode (some ⟨plan,plan.preheader⟩) 128 (initial p fun i => .num (.input i))
  let visit ← explore p mode (some ⟨plan,plan.latch⟩) 128 plan.abstractFrame
  guard (initial.uniform plan.fields && visit.uniform plan.fields)
  return ⟨plan.fields,initial,visit⟩

def visits (visit : Tree) (x : Nat → Nat) : Nat → Values → Result
  | 0, _ => .fault
  | k+1, s => visit.run x s (visits visit x k)

def Body.run (b : Body) (x : Nat → Nat) (k : Nat) :=
  b.initial.run x emptyValues (visits b.visit x k)

end Loop

end Oath.BIR
