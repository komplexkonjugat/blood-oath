import Oath.BIR.Simulation

/- Reconstruct a tree of nested visits. Each preheader binds a fresh
   continuation, with the original fuel. A latch may invoke an enclosing
   continuation directly. The key records both the target of the concrete
   jump and the product shape at the point of application. -/
namespace Oath.BIR.Structured

abbrev Key := Plan × Fields
abbrev Env (α : Type) := Key → α

def install (env : Env α) (key : Key) (v : α) : Env α :=
  fun other => if other = key then v else env other

inductive Path where
  | returned (a : Expr)
  | denied
  | fault
  | guard (c : Test) (body : Path)
  | branch (c : Test) (yes no : Path)
  | enter (plan : Plan) (xs : Transfer) (body : Path)
  | back (plan : Plan) (xs : Transfer)
  deriving Repr, DecidableEq

def Path.check (c : Option Test) (p : Path) :=
  match c with | some t => guard t p | none => p

abbrev Resume := Values → Result

def iterate (body : Resume → Resume) : Nat → Resume
  | 0 => fun _ => .fault
  | k+1 => body (iterate body k)

def Path.eval (x : Nat → Nat) (fuel : Nat) (w : Values) (env : Env Resume) : Path → Result
  | .returned a => .returned (a.atState x w)
  | .fault => .fault
  | .denied => .denied
  | .guard c t => if c.atState x w then t.eval x fuel w env else .fault
  | .branch c t f => if c.atState x w then t.eval x fuel w env else f.eval x fuel w env
  | .back plan xs => env (plan,schema xs) (transfer x w xs)
  | .enter plan xs t =>
    let step := fun more s => t.eval x fuel s (install env (plan,schema xs) more)
    iterate step fuel (transfer x w xs)

def Path.run (x : Nat → Nat) (fuel : Nat) (p : Path) :=
  p.eval x fuel emptyValues (fun _ _ => .fault)

theorem Path.check_eval (c : Option Test) (t : Path) :
    (check c t).eval x fuel w env =
      if (c.map (Test.atState x w)).getD true then t.eval x fuel w env else .fault := by
  cases c <;> rfl

-- A transfer rechecks every capture, including those unchanged by a
-- particular arm. It discards all register bindings and all dead slots.
def cut (plan : Plan) (s : Frame Cell) : Option Transfer := do
  let .resume xs ← (Cut.mk plan s.block).finish s | none
  return xs

def bound (n : Nat) (i : Expr) (b : Bounds) : Test :=
  let valid := Test.lt i (.lit n)
  match b with
  | .indexMax m => .both (.le i (.lit m)) valid
  | _ => valid

def memory (s : Frame Cell) : Memory → Option (Loc × Cell × Option Test)
  | .fill d n src => do
    let .num v ← s.get (.reg src) | none
    guard (v.depth < 10)
    return (.reg d,.bytes n (.fill v),none)
  | .load d slot index b _ => do
    let .bytes n a ← s.get (.slot slot) | none
    let .num i ← s.get (.reg index) | none
    guard (max a.depth i.depth < 10)
    return (.reg d,.num (.get a i),some (bound n i b))
  | .store slot index src b _ => do
    let .bytes n a ← s.get (.slot slot) | none
    let .num i ← s.get (.reg index) | none
    let .num v ← s.get (.reg src) | none
    guard (max a.depth (max i.depth v.depth) < 10)
    return (.slot slot,.bytes n (.put a i v),some (bound n i b))

def walk (p : Program) (mode : Mode) : Nat → Frame Cell → Option Path
  | 0, _ => none
  | n+1, s => do
    match ← s.fetch p with
    | .memory op =>
      let (d,v,c) ← memory s op
      return .check c (← walk p mode n (s.write d v))
    | .const d t v => walk p mode n (s.write (.reg d) (← constant t v))
    | .copy d src take =>
      walk p mode n (s.write d (← s.get src) (if take then some src else none))
    | .extend d src _ _ => walk p mode n (s.write (.reg d) (← s.get (.reg src)))
    | .trunc d src _ t =>
      let .num a ← s.get (.reg src) | none
      guard (a.depth < 10)
      walk p mode n (s.write (.reg d) (.num (.narrow t.width a)))
    | .toSigned d src _ =>
      let .num a ← s.get (.reg src) | none
      return .guard (.fits .i64 a) (← walk p mode n (s.write (.reg d) (.num a)))
    | .binary d t op _ i j _ =>
      let .num a ← s.get (.reg i) | none
      let .num b ← s.get (.reg j) | none
      guard (max a.depth b.depth < 10)
      let (v,c) ← calculate t a b op
      return .check c (← walk p mode n (s.write (.reg d) v))
    | .jump j =>
      match p.plans.find? (fun q => q.header == j) with
      | none => walk p mode n (s.goto j)
      | some q =>
        let xs ← cut q s
        if s.block = q.preheader then
          return .enter q xs (← walk p mode n q.abstractFrame)
        else
          guard (s.block = q.latch)
          return .back q xs
    | .branch i y n' =>
      let .bit c ← s.get (.reg i) | none
      return .branch c (← walk p mode n (s.goto y)) (← walk p mode n (s.goto n'))
    | .ret r =>
      let .num a ← s.get (.reg r) | none
      return .returned a
    | .trap k i => return if terminal mode 0 k i = .denied then .denied else .fault
    | _ => none

def recover (p : Program) (mode : Mode) :=
  walk p mode 128 (initial p fun i => .num (.input i))

end Oath.BIR.Structured
