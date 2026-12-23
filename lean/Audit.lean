import Oath
import Oath.Examples
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Human-readable reports plus a failing check. The allowlist excludes
   admitted proofs and every compiler or native evaluation oracle. -/
#print axioms Oath.Par.diamond
#print axioms Oath.Conv.vectorInj
#print axioms Oath.Conv.listInj
#print axioms Oath.Conv.idInj
#print axioms Oath.Conv.sigmaInj
#print axioms Oath.preservation
#print axioms Oath.Red.preserves
#print axioms Oath.Model.fundamental
#print axioms Oath.consistency
#print axioms Oath.extension_consistency
#print axioms Oath.module_consistency
#print axioms Oath.checkModule_sound
#print axioms Oath.checkModule_consistent
#print axioms Oath.Examples.derivation
#print axioms Oath.Examples.opaque_stuck

open Lean in
run_cmd
  for thm in [``Oath.Par.diamond, ``Oath.Conv.vectorInj, ``Oath.Conv.listInj,
              ``Oath.Conv.idInj, ``Oath.Conv.sigmaInj, ``Oath.preservation,
              ``Oath.Red.preserves, ``Oath.Model.fundamental, ``Oath.consistency,
              ``Oath.extension_consistency, ``Oath.module_consistency,
              ``Oath.checkModule_sound, ``Oath.checkModule_consistent,
              ``Oath.Examples.derivation, ``Oath.Examples.opaque_stuck] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
