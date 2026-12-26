import Oath.BIR.Symbolic

/- Walk each of two regions once: the entry (including its helpers) and
   the directly recursive definition. A call to that definition suspends
   the current path. Acyclic callees execute symbolically with their own
   frames. The symbolic path contains no measure or termination hints. -/
namespace Oath.BIR.Calls

inductive Atom where
  | num (a : Expr)
  | bit (b : Test)
  | pair (a b : Expr)
  | bytes (n : Nat) (a : ByteExpr)

def ofCell : Cell → Atom
  | .num a => .num a
  | .bit b => .bit b
  | .bytes n a => .bytes n a

-- Each continuation gains two input indices for the result, with
-- index 1 unused for a scalar call. Move the entire saved environment,
-- including previous sibling results, out of the way.
def extend (a b : α) (x : Nat → α) : Nat → α
  | 0 => a
  | 1 => b
  | i+2 => x i

mutual
def liftExpr : Expr → Expr
  | .input i => .input (i+2)
  | .field i => .field i
  | .lit n => .lit n
  | .add a b => .add (liftExpr a) (liftExpr b)
  | .sub a b => .sub (liftExpr a) (liftExpr b)
  | .mul a b => .mul (liftExpr a) (liftExpr b)
  | .div a d => .div (liftExpr a) d
  | .rem a d => .rem (liftExpr a) (liftExpr d)
  | .half a => .half (liftExpr a)
  | .narrow w a => .narrow w (liftExpr a)
  | .zip b w x y => .zip b w (liftExpr x) (liftExpr y)
  | .shl w x y => .shl w (liftExpr x) (liftExpr y)
  | .shr x y => .shr (liftExpr x) (liftExpr y)
  | .get a i => .get (liftBytes a) (liftExpr i)

def liftBytes : ByteExpr → ByteExpr
  | .buffer i => .buffer i
  | .fill v => .fill (liftExpr v)
  | .put a i v => .put (liftBytes a) (liftExpr i) (liftExpr v)
end

theorem lift_expr (e : Expr) :
    (liftExpr e).atState (extend a b x) w = e.atState x w := by
  induction e using Expr.rec
    (motive_2 := fun t => (liftBytes t).atState (extend a b x) w = t.atState x w)
    <;> simp only [liftExpr,liftBytes,Expr.atState,ByteExpr.atState, *] <;> rfl

theorem lift_bytes (t : ByteExpr) :
    (liftBytes t).atState (extend a b x) w = t.atState x w := by
  induction t using ByteExpr.rec
    (motive_1 := fun e => (liftExpr e).atState (extend a b x) w = e.atState x w)
    <;> first | apply lift_expr | simp only [liftBytes,ByteExpr.atState, *]

def liftTest : Test → Test
  | .lit b => .lit b
  | .flag i => .flag i
  | .eq a b => .eq (liftExpr a) (liftExpr b)
  | .ne a b => .ne (liftExpr a) (liftExpr b)
  | .le a b => .le (liftExpr a) (liftExpr b)
  | .lt a b => .lt (liftExpr a) (liftExpr b)
  | .fits t a => .fits t (liftExpr a)
  | .both a b => .both (liftTest a) (liftTest b)

def liftAtom : Atom → Atom
  | .num a => .num (liftExpr a)
  | .bit b => .bit (liftTest b)
  | .pair a b => .pair (liftExpr a) (liftExpr b)
  | .bytes n a => .bytes n (liftBytes a)

def mapFrame (g : α → β) (f : Frame α) : Frame β :=
  ⟨f.block,f.pc,fun j => (f.get j).map g⟩

def mapSaved (g : α → β) (s : Saved α) : Saved β :=
  ⟨s.id,mapFrame g s.frame,s.dst⟩

def mapStack (g : α → β) (s : Stack α) : Stack β :=
  ⟨s.id,mapFrame g s.frame,s.saved.map (mapSaved g)⟩

def bindResult (pair : Bool) (s : Stack Atom) (d : Nat) :=
  let v := if pair then Atom.pair (.input 0) (.input 1) else .num (.input 0)
  (mapStack liftAtom s).write (.reg d) v

inductive Path where
  | yield (a b : Expr)
  | denied
  | fault
  | guard (c : Test) (body : Path)
  | branch (c : Test) (yes no : Path)
  | call (arg : Expr) (next : Path)
  deriving DecidableEq, Repr

inductive Answer where
  | ok (a b : Nat)
  | denied
  | fault
  deriving DecidableEq, Repr

def Answer.observe : Answer → Result
  | .ok a _ => .returned a
  | .denied => .denied
  | .fault => .fault

def Path.run (pair : Bool) (x : Nat → Nat) (more : Nat → Answer) : Path → Answer
  | .yield a b => .ok (a.atState x emptyValues) (b.atState x emptyValues)
  | .denied => .denied
  | .fault => .fault
  | .guard c body => if c.eval x then body.run pair x more else .fault
  | .branch c t f => if c.eval x then t.run pair x more else f.run pair x more
  | .call a next =>
    match more (a.atState x emptyValues) with
    | .ok r s => next.run pair (extend r (if pair then s else 0) x) more
    | _ => .fault

def Path.check (c : Option Test) (body : Path) :=
  match c with | some b => guard b body | none => body

def Path.leaves : Path → Nat
  | .guard _ t | .call _ t => t.leaves
  | .branch _ t f => t.leaves + f.leaves
  | _ => 1

structure Region where
  target : Nat
  pair : Bool
  inner : Bool

def finish (pair : Bool) : Atom → Option Path
  | .num a => if pair then none else some (.yield a (.lit 0))
  | .pair a b => if pair then some (.yield a b) else none
  | .bit _ | .bytes .. => none

-- Besides the per-path step limit, charge both arms to a common leaf
-- budget. Many inlined calls cannot produce an exponential path tree.
def walk (p : Program) (mode : Mode) (r : Region) : Nat → Nat → Stack Atom → Option Path
  | 0, _, _ => none
  | fuel+1, leaves, s => do
    match ← s.frame.fetch p s.id with
    | .access _ | .memory _ => none
    | .const d t v =>
      walk p mode r fuel leaves (s.write (.reg d) (ofCell (← constant t v)))
    | .copy d src take =>
      walk p mode r fuel leaves (s.write d (← s.frame.get src) (if take then some src else none))
    | .extend d src _ _ =>
      walk p mode r fuel leaves (s.write (.reg d) (← s.frame.get (.reg src)))
    | .trunc d src _ t =>
      let .num a ← s.frame.get (.reg src) | none
      guard (a.depth < 10)
      walk p mode r fuel leaves (s.write (.reg d) (.num (.narrow t.width a)))
    | .toSigned d src _ =>
      let .num a ← s.frame.get (.reg src) | none
      return .guard (.fits .i64 a) (← walk p mode r fuel leaves (s.write (.reg d) (.num a)))
    | .binary d t op _ i j _ =>
      let .num a ← s.frame.get (.reg i) | none
      let .num b ← s.frame.get (.reg j) | none
      guard (max a.depth b.depth < 10)
      let (v,c) ← calculate t a b op
      return .check c (← walk p mode r fuel leaves (s.write (.reg d) (ofCell v)))
    | .tuple d i j =>
      let .num a ← s.frame.get (.reg i) | none
      let .num b ← s.frame.get (.reg j) | none
      walk p mode r fuel leaves (s.write (.reg d) (.pair a b))
    | .project d slot high =>
      let .pair a b ← s.frame.get (.slot slot) | none
      walk p mode r fuel leaves (s.write (.reg d) (.num (if high then b else a)))
    | .call d id i _ =>
      let .num a ← s.frame.get (.reg i) | none
      if id = r.target then
        return .call a (← walk p mode r fuel leaves (bindResult r.pair s d))
      else walk p mode r fuel leaves (s.enter d id (.num a))
    | .jump j => walk p mode r fuel leaves (s.goto j)
    | .branch i y n =>
      let .bit c ← s.frame.get (.reg i) | none
      guard (1 < leaves)
      let yes ← walk p mode r fuel (leaves-1) (s.goto y)
      let no ← walk p mode r fuel (leaves-yes.leaves) (s.goto n)
      return .branch c yes no
    | .ret i =>
      let v ← s.frame.get (.reg i)
      match s.saved with
      | [] => finish (r.inner && r.pair) v
      | f :: rest => walk p mode r fuel leaves (f.resume rest v)
    | .trap kind _ =>
      return if mode = .contract ∧ kind = .requiresClause ∧ r.inner = false ∧ s.saved = []
        then .denied else .fault

structure Body where
  pair : Bool
  entry : Path
  step : Path
  pre : Option Test := none
  deriving DecidableEq, Repr

def recover (p : Program) (mode : Mode) : Option Body := do
  let id ← p.recursive
  let f ← p.lookup id
  let pair := f.result == .pair
  let entry ← walk p mode ⟨id,pair,false⟩ 128 2048 (.top (initial p fun i => .num (.input i)))
  let step ← walk p mode ⟨id,pair,true⟩ 128 2048 ⟨id,argument (.num (.input 0)),[]⟩
  return ⟨pair,entry,step,none⟩

def recur (pair : Bool) (body : Path) : Nat → Nat → Answer
  | 0, _ => .fault
  | k+1, n => body.run pair (fun _ => n) (recur pair body k)

def Body.run (b : Body) (x : Nat → Nat) (k : Nat) : Result :=
  if (b.pre.map (Test.eval x)).getD true then
    (b.entry.run b.pair x (recur b.pair b.step k)).observe
  else .fault

def Body.check (b : Body) (c : Option Test) := {b with pre := c}

end Oath.BIR.Calls
