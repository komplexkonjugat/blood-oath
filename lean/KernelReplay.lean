import Oath
import Oath.Frame
import Lean

/- Reify the decoded `paths` tables as Lean data. Reading the bytes and
   identifying the file are external steps. The actual acceptance proof
   is by kernel reduction on those literals, independent of the CLI. -/
open Oath
deriving instance Lean.ToExpr for Oath.Prim
deriving instance Lean.ToExpr for Oath.Node
deriving instance Lean.ToExpr for Oath.Declaration

elab "pathsTables%" : term => do
  let some root ← IO.getEnv "OATH_PROOFS" | throwError "set OATH_PROOFS to the release proofs directory"
  let s ← Frame.readFile (System.FilePath.mk root / "paths.ocs")
  let p ← Frame.readFile (System.FilePath.mk root / "paths.ocp")
  let .ok data := Frame.decode s p | throwError "invalid paths frames"
  return Lean.toExpr data

def paths : Oath.Module × List Terms := pathsTables%

example : paths.1.map Oath.Declaration.name =
    ["Based", "point", "contraction", "apd", "pair_path"] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem paths_checked : checkModule 100000 paths.1 paths.2 = true := by decide

theorem paths_derivable : ModuleDerivable paths.1 paths.2 :=
  checkModule_sound _ _ _ paths_checked

#print axioms paths_derivable

open Lean in
run_cmd
  for ax in ← collectAxioms ``paths_derivable do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "paths_derivable depends on forbidden axiom {ax}"
