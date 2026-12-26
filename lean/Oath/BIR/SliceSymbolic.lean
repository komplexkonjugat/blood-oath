import Oath.BIR.Slice
import Oath.BIR.Calls

/- A path alternates ordinary scalar expressions with observations of an
   immutable view or a scalar call. Bind keeps the observation even when
   the destination is dead. Its continuation sees a fresh numeric input;
   previous inputs shift together and loop fields stay put. -/
namespace Oath.BIR.Slice

abbrev Oracle := Nat → Nat → Result

inductive Effect where
  | literal (n : Nat)
  | length (slot : Nat)
  | read (slot : Nat) (i : Expr) (b : Bounds)
  | trunc (a : Expr)
  | call (a b : Expr)
  deriving DecidableEq, Repr

def Effect.eval (xs : Views) (call : Oracle) (x : Nat → Nat) (w : Values) : Effect → Option Nat
  | .literal n => some n
  | .length s => some (xs s).length
  | .read s i b =>
    let j := i.atState x w
    if permits j b then (xs s)[j]? else none
  | .trunc a => some (narrow (a.atState x w))
  | .call a b =>
    let i := a.atState x w
    let j := b.atState x w
    if i < 2^32 ∧ j < 2^32 ∧ i < j then
      match call i j with
      | .returned n => some n
      | _ => none
    else none

inductive Path where
  | returned (a : Expr)
  | resume (xs : Transfer)
  | fault
  | guard (c : Test) (body : Path)
  | branch (c : Test) (yes no : Path)
  | bind (op : Effect) (next : Path)
  deriving DecidableEq, Repr

def Path.run (xs : Views) (call : Oracle) (x : Nat → Nat) (w : Values)
    (k : Values → Result) : Path → Result
  | .returned a => .returned (a.atState x w)
  | .resume ts => k (transfer x w ts)
  | .fault => .fault
  | .guard c t => if c.atState x w then t.run xs call x w k else .fault
  | .branch c t f => if c.atState x w then t.run xs call x w k else f.run xs call x w k
  | .bind op t =>
    match op.eval xs call x w with
    | none => .fault
    | some n => t.run xs call (Calls.extend n 0 x) w k

def Path.check (c : Option Test) (body : Path) :=
  match c with | some b => guard b body | none => body

def Path.uniform (fields : Fields) : Path → Bool
  | .resume ts => decide (schema ts = fields)
  | .guard _ t | .bind _ t => t.uniform fields
  | .branch _ t f => t.uniform fields && f.uniform fields
  | _ => true

def liftCell : Cell → Cell
  | .num a => .num (Calls.liftExpr a)
  | .bit b => .bit (Calls.liftTest b)
  | .bytes n t => .bytes n (Calls.liftBytes t)

def bindFrame (s : Frame Cell) (d : Nat) :=
  (Calls.mapFrame liftCell s).write (.reg d) (.num (.input 0))

def finish (edge : Cut) (s : Frame Cell) (offset : Nat) : Option Path := do
  guard (s.block = edge.fromBlock)
  guard (edge.plan.captures.all fun i => decide (s.get (.slot i) = some (.num (.input (i+offset)))))
  return .resume (← collect s edge.plan.fields)

def numeric (s : Frame Cell) (i : Nat) : Option Expr := do
  let .num a ← s.get (.reg i) | none
  return a

def effect (id : Option Nat) (s : Frame Cell) : Access → Option (Nat × Effect)
  | .length d slot => some (d,.length slot)
  | .index d slot i b _ => do return (d,.read slot (← numeric s i) b)
  | .trunc d i => do return (d,.trunc (← numeric s i))
  | .call d target i j _ => do
    guard (id = some target)
    return (d,.call (← numeric s i) (← numeric s j))

-- Definition identity is checked before a symbolic call is abstracted.
-- A large literal is never expanded as a unary numeral by the consumer.
def walk (p : Program) (id : Option Nat) (cut : Option Cut) :
    Nat → Nat → Frame Cell → Option Path
  | 0, _, _ => none
  | fuel+1, offset, s => do
    match ← s.fetch p with
    | .access op =>
      let (d,e) ← effect id s op
      return .bind e (← walk p id cut fuel (offset+2) (bindFrame s d))
    | .const d t v =>
      if v > 64 then
        return .bind (.literal v) (← walk p id cut fuel (offset+2) (bindFrame s d))
      walk p id cut fuel offset (s.write (.reg d) (← constant t v))
    | .copy d src take =>
      walk p id cut fuel offset (s.write d (← s.get src) (if take then some src else none))
    | .extend d src _ _ => walk p id cut fuel offset (s.write (.reg d) (← s.get (.reg src)))
    | .binary d t op _ i j _ =>
      let a ← numeric s i
      let b ← numeric s j
      guard (max a.depth b.depth < 10)
      let (v,c) ← calculate t a b op
      return .check c (← walk p id cut fuel offset (s.write (.reg d) v))
    | .jump j =>
      match cut with
      | some edge =>
        if j = edge.plan.header then finish edge s offset
        else walk p id cut fuel offset (s.goto j)
      | none => walk p id cut fuel offset (s.goto j)
    | .branch i y n =>
      let .bit c ← s.get (.reg i) | none
      let yes ← walk p id cut fuel offset (s.goto y)
      let no ← walk p id cut fuel offset (s.goto n)
      return .branch c yes no
    | .ret r => return .returned (← numeric s r)
    | .trap .. => return .fault
    | .tuple .. | .project .. | .call .. | .memory _ | .trunc .. | .toSigned .. => none

structure Body where
  fields : Fields
  initial : Path
  visit : Path
  deriving DecidableEq, Repr

def recoverVisit (p : Program) (id : Option Nat) : Option Path :=
  match p.loop with
  | some plan => walk p id (some ⟨plan,plan.latch⟩) 128 0 plan.abstractFrame
  | none => some Path.fault

def recover (p : Program) (id : Option Nat) : Option Body := do
  let init ← walk p id (p.loop.map fun plan => ⟨plan,plan.preheader⟩) 128 0
    (initial p fun i => .num (.input i))
  let fields := (p.loop.map Plan.fields).getD []
  let visit ← recoverVisit p id
  guard (init.uniform fields && visit.uniform fields)
  return ⟨fields,init,visit⟩

def visits (visit : Path) (xs : Views) (call : Oracle) (x : Nat → Nat) : Nat → Values → Result
  | 0, _ => .fault
  | n+1, w => visit.run xs call x w (visits visit xs call x n)

def Body.run (b : Body) (xs : Views) (call : Oracle) (x : Nat → Nat) (k : Nat) :=
  b.initial.run xs call x emptyValues (visits b.visit xs call x k)

def Body.uniform (b : Body) :=
  b.initial.uniform b.fields = true ∧ b.visit.uniform b.fields = true

theorem uniform_of_recover (h : recover p target = some b) : b.uniform := by
  unfold recover at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟩,ok,r⟩ := Option.bind_eq_some_iff.mp h
  cases r
  unfold guard at ok
  split at ok
  · exact Bool.and_eq_true_iff.mp ‹_›
  · contradiction

end Oath.BIR.Slice
