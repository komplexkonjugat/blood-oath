import Oath
import Oath.Examples
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Human-readable reports plus a failing check. The allowlist excludes
   admitted proofs and every compiler or native evaluation oracle. -/
#print axioms Oath.Par.diamond
#print axioms Oath.Red.join
#print axioms Oath.Conv.piInj
#print axioms Oath.Conv.univInj
#print axioms Oath.Conv.boolNe
#print axioms Oath.Conv.vectorInj
#print axioms Oath.Conv.listInj
#print axioms Oath.Conv.idInj
#print axioms Oath.Conv.sigmaInj
#print axioms Oath.preservation
#print axioms Oath.Red.preserves
#print axioms Oath.Root.preserves
#print axioms Oath.Model.Code.coherent
#print axioms Oath.Model.below_spec
#print axioms Oath.Model.primitive
#print axioms Oath.Model.fundamental
#print axioms Oath.consistency
#print axioms Oath.extension_consistency
#print axioms Oath.module_consistency
#print axioms Oath.signature_formed
#print axioms Oath.Derives.counts
#print axioms Oath.action_replace
#print axioms Oath.action_up
#print axioms Oath.Red.betaMany
#print axioms Oath.Ty.appMany
#print axioms Oath.checkModule_sound
#print axioms Oath.checkModule_zero
#print axioms Oath.checkModule_consistent
#print axioms Oath.checkModule_prefixes
#print axioms Oath.Derives.no_contradiction
#print axioms Oath.Valid.delta
#print axioms Oath.Red.opaqueSlot
#print axioms Oath.opaque_ne_rigid
#print axioms Oath.Segments.result
#print axioms Oath.Segments.validAfter
#print axioms Oath.Segments.chain
#print axioms Oath.Segments.closeModule
#print axioms Oath.Examples.checked
#print axioms Oath.Examples.derivation
#print axioms Oath.Examples.opaque_stuck
#print axioms Oath.Examples.unused_cycle
#print axioms Oath.Examples.wrong_index
#print axioms Oath.Examples.ignored_branch

open Lean in
run_cmd
  -- Also check declarations outside the printed selection, including private
  -- lemmas in the imported Oath modules. Use the module of origin because
  -- generated and private names need not begin with the Oath namespace.
  let env ← getEnv
  let mut count : Nat := 0
  for (name,_) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless `Oath |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
    count := count + 1
  if count == 0 then throwError "expected imported Oath declarations"
  logInfo m!"Audited {count} declarations in the imported Oath modules"
