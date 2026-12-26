import Replay

/- Split the independent validation of a combined graph into reductions
   for each linked computation, each root pair and the equality. Reified
   programs and paths are hints: linkRun must reproduce both from the
   actual octets, including every call, projection and branch. -/
open Oath Oath.BIR Oath.Segments

deriving instance Lean.ToExpr for BIR.Ty
deriving instance Lean.ToExpr for Trap
deriving instance Lean.ToExpr for Loc
deriving instance Lean.ToExpr for Bin
deriving instance Lean.ToExpr for Bounds
deriving instance Lean.ToExpr for Access
deriving instance Lean.ToExpr for Memory
deriving instance Lean.ToExpr for Instr
deriving instance Lean.ToExpr for FieldTy
deriving instance Lean.ToExpr for Plan
deriving instance Lean.ToExpr for BIR.Function
deriving instance Lean.ToExpr for Program
deriving instance Lean.ToExpr for BIR.Expr, ByteExpr
deriving instance Lean.ToExpr for Test
deriving instance Lean.ToExpr for Cell
deriving instance Lean.ToExpr for Tree
deriving instance Lean.ToExpr for Loop.Body
deriving instance Lean.ToExpr for Structured.Path
deriving instance Lean.ToExpr for Calls.Path
deriving instance Lean.ToExpr for Calls.Body
deriving instance Lean.ToExpr for Computation

namespace Replay

def reifyLink (bytes : List Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let some run := linkRun .frozen bytes | throwError "could not decode and reconstruct BIR"
  return Lean.toExpr run

abbrev Reconstruction := Program × Computation
abbrev Linked (bytes : List Nat) (run : Reconstruction) := linkRun .frozen bytes = some run

-- Use the stack reader for the large final statement.
def conclusion (m : Oath.Module) (i : Nat) : Option Term := do
  let d ← m[i]?
  guard d.definition.isNone
  stackTable i d.statement

theorem conclusion_eq (m : Oath.Module) (i : Nat) : conclusion m i = theoremAt m i := by
  simp only [conclusion,theoremAt,table_stack]

def checks (g : Graph) (recursive : Bool) :=
  let m := Graph.statements g
  Frozen.libraries g true recursive && pinned m && signedPins m && Loop.pinned m 204 &&
    decide (recursive = true → Calls.pinned m 221 = true)

abbrev Roles (c : Frozen) (g : Graph) (i : Nat) (l : Reconstruction) :=
  c.rootsAt g (Graph.statements g) i l.1 l.2 = true

theorem validatePair {c : BIR.Equiv} {g : Graph} {x y : Reconstruction} {i j : Nat}
    (a : Linked left x) (b : Linked right y)
    (layout : BIR.Equiv.pair g (x.2.recursive || y.2.recursive) = some (i,j))
    (libraries : checks g (x.2.recursive || y.2.recursive) = true)
    (first : Roles c.left g i x) (second : Roles c.right g j y)
    (last : conclusion (Graph.statements g) ((Graph.statements g).length - 1) =
      some (BIR.Equiv.equality x.2 y.2)) :
    c.validate left right g = true := by
  rw [conclusion_eq] at last
  unfold Linked at a b
  unfold Roles at first second
  unfold checks at libraries
  simp only [BIR.Equiv.validate,a,b,Option.any_some,layout,libraries,first,second,last,
    decide_true,Bool.and_true]

end Replay
