import Oath.BIR.Machine

/- Independently reconstruct the Run tree. An arithmetic instruction
   generates a guard even if the linked opcode asserts its proof. We do
   not read symbolic expressions, paths or guard sites from the producer. -/
namespace Oath.BIR

inductive Expr where
  | input (i : Nat)
  | lit (n : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | div (x : Expr) (pred : Nat) -- the constant divisor is pred+1
  | half (x : Expr)
  deriving Repr, DecidableEq

inductive Test where
  | lit (b : Bool)
  | eq (x y : Expr)
  | le (x y : Expr)
  | lt (x y : Expr)
  | fits (t : Ty) (x : Expr)
  | both (a b : Test)
  deriving Repr, DecidableEq

inductive Cell where
  | num (e : Expr)
  | bit (b : Test)
  deriving Repr, DecidableEq

inductive Tree where
  | returned (x : Expr)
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

def Expr.eval (x : Nat → Nat) : Expr → Nat
  | .input i => x i
  | .lit n => n
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a d => a.eval x / (d+1)
  | .half a => a.eval x / 2

def Test.eval (x : Nat → Nat) : Test → Bool
  | .lit b => b
  | .eq a b => decide (a.eval x = b.eval x)
  | .le a b => decide (a.eval x ≤ b.eval x)
  | .lt a b => decide (a.eval x < b.eval x)
  | .fits t a => decide (a.eval x < 2 ^ t.bits)
  | .both a b => a.eval x && b.eval x

def Cell.eval (x : Nat → Nat) : Cell → Nat
  | .num a => a.eval x
  | .bit b => (b.eval x).toNat

def Tree.eval (x : Nat → Nat) : Tree → Result
  | .returned a => .returned (a.eval x)
  | .denied => .denied
  | .fault => .fault
  | .guard c t => if c.eval x then t.eval x else .fault
  | .branch c t f => if c.eval x then t.eval x else f.eval x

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
  | .sub => some (.num (.sub a b),some (.le b a))
  | .mul => some (.num (.mul a b),some (.fits t (.mul a b)))
  | .div =>
    match b with
    | .lit (d+1) =>
      let q := if t ≠ .i64 ∧ d = 1 then Expr.half a else .div a d
      some (.num q,some (.lt (.lit 0) b))
    | _ => none
  | .eq => some (.bit (.eq a b),none)
  | .lt => some (.bit (.lt a b),none)
  | .le => some (.bit (.le a b),none)
  | .gt => some (.bit (.lt b a),none)
  | .ge => some (.bit (.le b a),none)

-- Keep sharing in an untrusted register graph from producing an
-- exponentially large expression on export. Check before every extension.
def Expr.depth : Expr → Nat
  | .input _ | .lit _ => 0
  | .half a | .div a _ => a.depth+1
  | .add a b | .sub a b | .mul a b => max a.depth b.depth+1

def constant (t : Ty) (v : Nat) : Option Cell :=
  if t = .bool then
    match v with
    | 0 => some (.bit (.lit false))
    | 1 => some (.bit (.lit true))
    | _ => none
  else some (.num (.lit v))

def trace (p : Program) (mode : Mode) : Nat → Frame Cell → Option Tree
  | 0, _ => none
  | fuel+1, s => do
    match ← s.fetch p with
    | .const d t v => trace p mode fuel (s.write (.reg d) (← constant t v))
    | .copy d src take =>
      trace p mode fuel (s.write d (← s.get src) (if take then some src else none))
    | .extend d src _ _ => trace p mode fuel (s.write (.reg d) (← s.get (.reg src)))
    | .binary d t op _ i j _ =>
      let .num a ← s.get (.reg i) | none
      let .num b ← s.get (.reg j) | none
      guard (max a.depth b.depth < 10)
      let (v,c) ← calculate t a b op
      return .check c (← trace p mode fuel (s.write (.reg d) v))
    | .jump j => trace p mode fuel (s.goto j)
    | .branch i y n =>
      let .bit c ← s.get (.reg i) | none
      let yes ← trace p mode fuel (s.goto y)
      let no ← trace p mode fuel (s.goto n)
      return .choose c yes no
    | .ret r =>
      let .num a ← s.get (.reg r) | none
      return .returned a
    | .trap k i => return .stop (terminal mode 0 k i)

def reconstruct (p : Program) (mode : Mode) : Option Tree :=
  trace p mode 128 (start p fun i => .num (.input i))

end Oath.BIR
