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
#print axioms Oath.Segments.resume
#print axioms Oath.Segments.table_stack
#print axioms Oath.Segments.afterPart
#print axioms Oath.Segments.finishParts
#print axioms Oath.Segments.Restricts.bind
#print axioms Oath.Segments.Chunk.declareStep
#print axioms Oath.Segments.splitStep
#print axioms Oath.Segments.extend_bindings
#print axioms Oath.Segments.chainBindings
#print axioms Oath.Segments.theoremStep
#print axioms Oath.Segments.closeModule
#print axioms Oath.Term.reloc_rename
#print axioms Oath.Term.reloc_sub
#print axioms Oath.Term.reloc_inst
#print axioms Oath.Embedding.extend
#print axioms Oath.Embedding.widen
#print axioms Oath.Embedding.definition
#print axioms Oath.Embedding.opaque
#print axioms Oath.Lookup.relocate
#print axioms Oath.Par.relocate
#print axioms Oath.Red.relocate
#print axioms Oath.Conv.relocate
#print axioms Oath.Ty.relocate
#print axioms Oath.table_reloc
#print axioms Oath.table_bound
#print axioms Oath.LocalTables.reflect
#print axioms Oath.LocalTables.counts
#print axioms Oath.Derives.relocate
#print axioms Oath.Derives.prefixOf
#print axioms Oath.Derives.binding
#print axioms Oath.Derives.transparency
#print axioms Oath.Graph.imports_iff
#print axioms Oath.Graph.imported_iff
#print axioms Oath.Graph.imported_at
#print axioms Oath.Graph.statement_at
#print axioms Oath.Graph.root_reaches
#print axioms Oath.Graph.ready_at
#print axioms Oath.Graph.slot_injective
#print axioms Oath.Graph.Block.bounds
#print axioms Oath.Segments.chainRelocated
#print axioms Oath.Segments.chainGraph
#print axioms Oath.Segments.afterBlock
#print axioms Oath.Segments.graphResult
#print axioms Oath.checkGraph_sound
#print axioms Oath.checkGraph_zero
#print axioms Oath.checkGraph_prefixes
#print axioms Oath.checkGraph_binding
#print axioms Oath.checkGraph_opaque
#print axioms Oath.Examples.checked
#print axioms Oath.Examples.derivation
#print axioms Oath.Examples.opaque_stuck
#print axioms Oath.Examples.unused_cycle
#print axioms Oath.Examples.wrong_index
#print axioms Oath.Examples.ignored_branch
#print axioms Oath.Examples.diamond_order
#print axioms Oath.Examples.diamond_checked
#print axioms Oath.Examples.diamond_derivable
#print axioms Oath.Examples.diamond_sibling
#print axioms Oath.Examples.diamond_dependency
#print axioms Oath.Examples.diamond_reordered
#print axioms Oath.Model.sound
#print axioms Oath.BIR.denied_iff
#print axioms Oath.BIR.Finishes.progress
#print axioms Oath.BIR.Finishes.deterministic
#print axioms Oath.BIR.Finishes.terminates
#print axioms Oath.BIR.runSteps_sound
#print axioms Oath.BIR.calculate_sound
#print axioms Oath.BIR.explore_sound
#print axioms Oath.BIR.trace_sound
#print axioms Oath.BIR.reconstruct_sound
#print axioms Oath.BIR.checked_def
#print axioms Oath.BIR.checked_root
#print axioms Oath.BIR.canonical_number
#print axioms Oath.BIR.canonical_bit
#print axioms Oath.BIR.canonical_pair
#print axioms Oath.BIR.path_number
#print axioms Oath.BIR.path_bit
#print axioms Oath.BIR.library_of_checked
#print axioms Oath.BIR.Library.product
#print axioms Oath.BIR.Library.remainder
#print axioms Oath.BIR.Library.quotient
#print axioms Oath.BIR.Library.expr
#print axioms Oath.BIR.Library.test
#print axioms Oath.BIR.Library.tree
#print axioms Oath.BIR.Library.total
#print axioms Oath.BIR.Library.correct
#print axioms Oath.BIR.Library.admitted
#print axioms Oath.BIR.Library.onDomain
#print axioms Oath.BIR.Library.mean
#print axioms Oath.BIR.Signed.digit_denotes
#print axioms Oath.BIR.Signed.product
#print axioms Oath.BIR.normal_execution
#print axioms Oath.BIR.denied_execution
#print axioms Oath.BIR.Loop.recover_sound
#print axioms Oath.BIR.Loop.tuple_reads
#print axioms Oath.BIR.Loop.pins_of_checked
#print axioms Oath.BIR.Loop.witness
#print axioms Oath.BIR.Loop.Pins.finite
#print axioms Oath.BIR.Loop.Pins.terminates
#print axioms Oath.BIR.Loop.Pins.exactRun
#print axioms Oath.BIR.Loop.Pins.live
#print axioms Oath.BIR.Loop.Pins.equalRuns
#print axioms Oath.BIR.Loop.Body.denotes
#print axioms Oath.BIR.Loop.normal_execution
#print axioms Oath.BIR.Loop.denied_execution
#print axioms Oath.BIR.Calls.walk_sound
#print axioms Oath.BIR.Calls.recur_sound
#print axioms Oath.BIR.Calls.recover_sound
#print axioms Oath.BIR.Calls.pins_of_checked
#print axioms Oath.BIR.Calls.Path.sub_render
#print axioms Oath.BIR.Calls.Body.sub_family
#print axioms Oath.BIR.Calls.Path.denotes
#print axioms Oath.BIR.Calls.Body.denotes
#print axioms Oath.BIR.Calls.normal_execution
#print axioms Oath.BIR.Calls.denied_execution
#print axioms Oath.BIR.Computation.family_denotes
#print axioms Oath.BIR.Computation.admitted
#print axioms Oath.BIR.Computation.correct
#print axioms Oath.BIR.Contract.checkModule_adequate
#print axioms Oath.BIR.Contract.refuse_denied
#print axioms Oath.BIR.Frozen.checkGraph_adequate
#print axioms Oath.BIR.Frozen.refuse_mismatch
#print axioms Oath.BIR.Equiv.sound
#print axioms Oath.BIR.Equiv.checkGraph_adequate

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
