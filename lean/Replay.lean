import Oath
import Oath.GraphFrame
import Lean

/- Reusable artifact reification and segmented kernel reductions.
   The reader selects literal inputs. Every claimed intermediate value,
   including reified expansions of large tables, is checked by the kernel. -/
open Oath Oath.Segments

deriving instance Lean.ToExpr for Oath.Prim
deriving instance Lean.ToExpr for Oath.Term
deriving instance Lean.ToExpr for Oath.Node
deriving instance Lean.ToExpr for Oath.Declaration
deriving instance Lean.ToExpr for Oath.Segment

abbrev Tables := Oath.Module × List Terms

private def proofDir : Lean.Elab.Term.TermElabM System.FilePath := do
  let some root ← IO.getEnv "OATH_PROOFS" | throwError "set OATH_PROOFS to the artifact directory"
  return root

def readTables (name : String) : Lean.Elab.Term.TermElabM Tables := do
  let root ← proofDir
  let s ← Frame.readFile (root / s!"{name}.ocs")
  let p ← Frame.readFile (root / s!"{name}.ocp")
  let .ok data := Frame.decode s p | throwError "invalid {name} frames"
  return data

elab "oathTables% " file:str : term => do
  return Lean.toExpr (← readTables file.getString)

def readGraph (name : String) : Lean.Elab.Term.TermElabM Graph := do
  let root ← proofDir
  let (s,p) ← Frame.graphFiles (root / s!"{name}.ogs") (root / s!"{name}.ogp")
  let .ok g := Frame.decodeGraph s p | throwError "invalid {name} graph"
  return g

elab "oathGraph% " file:str : term => do
  return Lean.toExpr (← readGraph file.getString)

elab "oathBir% " file:str : term => do
  let bytes ← Frame.readFile ((← proofDir) / s!"{file.getString}.bir") 65536
  return Lean.toExpr (bytes.data.toList.map UInt8.toNat)

def witnesses (d : Tables) (n : Nat) := ((d.1.take n).filter (·.definition.isNone)).length

def reifyTheorem (d : Tables) (i : Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let some decl := d.1[i]? | throwError "no declaration at {i}"
  let some proof := d.2[witnesses d i]? | throwError "no witness for {i}"
  let some A := table i decl.statement | throwError "invalid statement at {i}"
  let some t := table i proof | throwError "invalid proof at {i}"
  -- Bound the tree walk before ToExpr, even for an exponential input DAG.
  let mut todo := [A,t]
  for _ in [:8192] do
    let node::rest := todo | break
    todo := match node with
      | .pi x y | .lam x y | .app x y => x::y::rest
      | _ => rest
  unless todo.isEmpty do throwError "oversized theorem reification at {i}"
  return Lean.toExpr (A,t)

elab "oathTheorem% " file:str slot:num : term => do
  reifyTheorem (← readTables file.getString) slot.getNat

abbrev Through (d : Tables) (n gas : Nat) :=
  remaining .start (d.1.take n) (d.2.take (witnesses d n)) 2000000 = some gas

theorem nextStep {d : Tables} {i j gas left : Nat}
    (h : Through d i gas) (a : i ≤ j) (b : witnesses d i ≤ witnesses d j)
    (r : remaining (validBindings h) ((d.1.drop i).take (j-i))
      ((d.2.drop (witnesses d i)).take (witnesses d j - witnesses d i)) gas = some left) :
    Through d j left := by
  have c := chainBindings h r
  rw [← List.take_add, ← List.take_add, Nat.add_sub_of_le a, Nat.add_sub_of_le b] at c
  exact c

theorem reusePrefix {a b : Tables} {i gas : Nat} (h : Through a i gas)
    (m : b.1.take i = a.1.take i)
    (p : b.2.take (witnesses b i) = a.2.take (witnesses a i)) : Through b i gas := by
  unfold Through
  rw [m,p]
  exact h

namespace Replay

scoped macro "afterSlot " h:ident : term =>
  `(nextStep $h (by decide) (by decide) (by decide +kernel))

scoped macro "samePrefix " h:ident : term =>
  `(reusePrefix $h (by decide +kernel) (by decide +kernel))

-- Separate lemmas release the two expansions before checking the
-- declaration. The supplied fuel is the amount after the declaration tick.
scoped macro "largeStep " h:ident " using " terms:ident " at " gas:num : term =>
  `(nextStep $h (by decide) (by decide)
      (theoremStep _ (A := ($terms).1) (t := ($terms).2) (f := $gas)
        (by decide +kernel)
        (by rw [table_stack]; decide +kernel)
        (by rw [table_stack]; decide +kernel)
        (by decide +kernel)))

scoped macro "advance " h:ident " to " g:ident : term =>
  `(afterBlock $h $g (by decide +kernel) (by decide +kernel) (by decide) (by decide))

end Replay
