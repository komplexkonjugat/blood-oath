import Lean.Data.Json

/- Optional independent kernel check after the clean build. Export the
   named theorems with their full dependencies. Do not export the rest
   of the compiler environment, which includes unused axiom declarations. -/
open Lean

private def roots (file : System.FilePath) : IO (Array String) := do
  let marker := "#print axioms "
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let names := lines.filterMap fun line =>
    if line.startsWith marker then some (line.drop marker.length).toString.trimAscii.toString
    else none
  unless !names.isEmpty && names.all (· != "") && names.eraseDups.length == names.length do
    throw (IO.userError s!"empty or duplicate theorem selection in {file}")
  return names.toArray

private def check (modules names : Array String) : IO Unit := IO.FS.withTempDir fun dir => do
  let bin := (← IO.appPath).parent.getD "."
  let path := dir / "proofs.ndjson"
  let config := dir / "nanoda.json"
  let data ← IO.Process.output {
    cmd := "lake", args := #["env",(bin / "leanexport").toString] ++ modules ++ #["--"] ++ names,
    env := #[("LEAN_ABORT_ON_PANIC",some "1")] }
  unless data.exitCode == 0 && data.stderr.isEmpty && data.stdout.contains "\"thm\":" do
    throw (IO.userError s!"failed to export Lean proofs: {data.stderr}")
  IO.FS.writeFile path data.stdout
  -- nanoda verifies the dependency closure, including all imported proof
  -- bodies. Request every root explicitly: missing declarations are fatal.
  let settings := fun (allowed : List String) => Json.mkObj [
    ("export_file_path",toJson path.toString),
    ("permitted_axioms",toJson allowed),
    ("unpermitted_axiom_hard_error",true),
    ("num_threads",1), ("stack_size_bytes",268435456),
    ("nat_extension",true), ("string_extension",true),
    ("pp_declars",toJson names), ("pp_to_stdout",true), ("print_success_message",true)]
  let invoke := fun allowed => do
    IO.FS.writeFile config (settings allowed).compress
    IO.Process.output {cmd := (bin / "nanoda_bin").toString, args := #[config.toString]}
  -- The closure does use choice. A reduced allowlist must reject it.
  let negative ← invoke ["propext","Quot.sound"]
  unless negative.exitCode != 0 && negative.stderr.contains "unpermitted axiom \"Classical.choice\"" do
    throw (IO.userError s!"unexpected result of nanoda axiom control: {negative.stderr}")
  let result ← invoke ["propext","Classical.choice","Quot.sound"]
  unless result.exitCode == 0 && result.stdout.contains "declarations with no errors" do
    throw (IO.userError s!"nanoda rejected export ({result.exitCode}): {result.stderr}")
  for name in names do
    unless result.stdout.contains s!"theorem {name} " do
      throw (IO.userError s!"missing exported theorem: {name}")
  IO.println s!"nanoda: {names.size} theorems and their dependencies"
  for line in result.stdout.splitOn "\n" do
    if line.startsWith "Checked " || line.startsWith "axiom " then IO.println line

def main (args : List String) : IO Unit := do
  let names ← roots "Audit.lean"
  unless names.size >= 221 &&
      ["Oath.action_replace","Oath.action_up","Oath.Red.betaMany","Oath.Ty.appMany",
       "Oath.checkModule_sound","Oath.consistency","Oath.module_consistency",
       "Oath.extension_consistency","Oath.checkModule_prefixes","Oath.Red.opaqueSlot",
       "Oath.Segments.chain","Oath.Term.reloc_sub","Oath.Embedding.opaque","Oath.table_reloc",
       "Oath.table_bound","Oath.Ty.relocate","Oath.Derives.relocate","Oath.Graph.imported_iff",
       "Oath.Graph.imported_at","Oath.Graph.statement_at","Oath.Graph.root_reaches",
       "Oath.Graph.slot_injective","Oath.LocalTables.counts","Oath.Segments.chainRelocated",
       "Oath.Segments.chainGraph","Oath.Segments.afterBlock","Oath.checkGraph_sound",
       "Oath.checkGraph_zero","Oath.checkGraph_prefixes","Oath.checkGraph_binding","Oath.checkGraph_opaque",
        "Oath.Examples.checked","Oath.Examples.derivation","Oath.Examples.opaque_stuck",
        "Oath.Examples.unused_cycle","Oath.Examples.wrong_index","Oath.Examples.ignored_branch",
        "Oath.Examples.diamond_order","Oath.Examples.diamond_checked",
        "Oath.Examples.diamond_derivable","Oath.Examples.diamond_sibling",
       "Oath.Examples.diamond_dependency","Oath.Examples.diamond_reordered",
       "Oath.Segments.table_stack","Oath.Segments.extend_bindings","Oath.Segments.chainBindings",
       "Oath.Segments.theoremStep","Oath.Segments.afterPart","Oath.Segments.finishParts",
       "Oath.Segments.Chunk.declareStep","Oath.Segments.splitStep","Oath.Model.sound","Oath.BIR.denied_iff",
       "Oath.BIR.Finishes.progress","Oath.BIR.Finishes.deterministic","Oath.BIR.Finishes.terminates",
       "Oath.BIR.runSteps_sound","Oath.BIR.Contract.refuse_denied",
       "Oath.BIR.trace_sound","Oath.BIR.reconstruct_sound","Oath.BIR.checked_root",
       "Oath.BIR.checked_def","Oath.BIR.canonical_number","Oath.BIR.canonical_bit",
       "Oath.BIR.canonical_pair","Oath.BIR.path_number","Oath.BIR.path_bit",
       "Oath.BIR.Library.tree","Oath.BIR.Library.correct","Oath.BIR.Library.onDomain",
        "Oath.BIR.Library.product","Oath.BIR.Library.quotient","Oath.BIR.Library.remainder","Oath.BIR.explore_sound",
       "Oath.BIR.Loop.recover_sound","Oath.BIR.Loop.tuple_reads","Oath.BIR.Loop.pins_of_checked",
       "Oath.BIR.Loop.witness","Oath.BIR.Loop.Pins.finite","Oath.BIR.Loop.Pins.terminates",
       "Oath.BIR.Loop.Pins.exactRun","Oath.BIR.Loop.Pins.live","Oath.BIR.Loop.Pins.equalRuns",
        "Oath.BIR.Loop.Body.denotes","Oath.BIR.Loop.normal_execution","Oath.BIR.Loop.denied_execution",
        "Oath.BIR.Library.guarded_rem","Oath.BIR.Library.number","Oath.BIR.Library.put_denotes",
         "Oath.BIR.Library.bytes","Oath.BIR.load_store_same","Oath.BIR.load_store_other",
         "Oath.BIR.Words.sub_fold","Oath.BIR.Words.power_denotes","Oath.BIR.Words.narrow_denotes",
         "Oath.BIR.Words.fold_denotes","Oath.BIR.Words.bit","Oath.BIR.Words.mask_test",
         "Oath.BIR.Words.store_bit","Oath.BIR.Library.expr",
        "Oath.BIR.Structured.index_sound","Oath.BIR.Structured.maximum_first","Oath.BIR.Structured.outside",
        "Oath.BIR.Structured.memory_sound","Oath.BIR.Structured.Resumes.install_step",
        "Oath.BIR.Structured.walk_sound","Oath.BIR.Structured.Path.render_denotes",
        "Oath.BIR.Structured.Path.denotes","Oath.BIR.Structured.normal_execution",
        "Oath.BIR.Structured.denied_execution",
        "Oath.BIR.Calls.walk_sound","Oath.BIR.Calls.recur_sound","Oath.BIR.Calls.recover_sound",
        "Oath.BIR.Calls.pins_of_checked","Oath.BIR.Calls.Path.sub_render","Oath.BIR.Calls.Body.sub_family",
        "Oath.BIR.Calls.Path.denotes","Oath.BIR.Calls.Body.denotes",
        "Oath.BIR.Calls.normal_execution","Oath.BIR.Calls.denied_execution",
       "Oath.BIR.Computation.family_denotes","Oath.BIR.Computation.correct","Oath.BIR.Computation.admitted",
       "Oath.BIR.Contract.checkModule_adequate","Oath.BIR.Frozen.checkGraph_adequate",
        "Oath.BIR.Frozen.refuse_mismatch","Oath.BIR.Equiv.sound","Oath.BIR.Equiv.checkGraph_adequate",
        "Oath.BIR.Frozen.counter_sound","Oath.BIR.Frozen.checkGraph_refutes",
        "Oath.BIR.Slice.load_word","Oath.BIR.Slice.maximum_first","Oath.BIR.Slice.narrow_iff",
        "Oath.BIR.Slice.return_to_caller","Oath.BIR.Slice.denial_blames_caller",
        "Oath.BIR.Slice.observe_sound","Oath.BIR.Slice.walk_sound","Oath.BIR.Slice.recover_sound",
        "Oath.BIR.Slice.pins_of_checked","Oath.BIR.Slice.Pins.read","Oath.BIR.Slice.Pins.trunc",
        "Oath.BIR.Slice.Pins.legal","Oath.BIR.Slice.Effect.denotes","Oath.BIR.Slice.Path.denotes",
        "Oath.BIR.Slice.Body.denotes","Oath.BIR.Slice.Callee.covered","Oath.BIR.Slice.Callee.sound",
        "Oath.BIR.Slice.Spec.checkGraph_adequate","Oath.BIR.Slice.Spec.refuse",
         "Oath.BIR.Slice.Spec.checkGraph_substitution","Oath.BIR.Slice.Spec.counter_sound",
          "Oath.BIR.Slice.Spec.checkGraph_refutes","Checks.Primes.pairs_iff","Checks.Primes.recurrence",
          "Checks.Primes.count_denotes","Checks.Primes.interprets","Checks.Primes.adequate",
           "Checks.Primes.substitution","Checks.Primes.refuted","Checks.Primes.mask_refuted"].all names.contains do
    throw (IO.userError "incomplete formal theorem selection")
  let refusals ← roots "Refusal.lean"
  unless ["refuse_entry","observation","mismatch","mismatchView","guard_refused","branch_refused",
          "mul_refused","back_refused","rise_refused","field_refused","read_refused","call_refused",
          "point_mismatch","rem_refused","store_refused","load_refused","index_refused",
           "stale_refused","nest_refused",
           "word_refusal","width_refused","mask_refused","arithmetic_refused","checked_refused",
           "inferred_refused","andOr_refused","neighbor_refused","proved_refused",
          "budget"].all (fun n => refusals.contains s!"Refusal.{n}") do
    throw (IO.userError "incomplete universal refusal or kernel smoke suite")
  let base := #["Oath","Oath.Examples","Refusal","Checks.PrimeSpec"]
  let names := names ++ refusals
  match args with
  | [] => check base names
  | ["--full-artifacts"] =>
    let pairs ← roots "KernelReplay.lean"
    unless pairs.size >= 32 && ["paths_derivable","flags_derivable","halves_derivable","unsigned_derivable",
             "execution_derivable","bridge_derivable","midpoint_derivable",
             "midpoint_u32_derivable","remaining_checked","remaining_derivable",
             "iteration_derivable","scan_derivable","unsigned_graph_run",
            "unsigned_graph_derivable","unsigned_graph_refused","double_graph_run",
            "double_graph_checked","double_graph_derivable"].all pairs.contains do
      throw (IO.userError "incomplete artifact theorem selection")
    let scalar ← roots "ScalarReplay.lean"
    unless ["remaining_validated","midpoint_validated","double_validated",
            "remaining_adequate","midpoint_adequate","double_adequate",
            "remaining_semantics","midpoint_semantics","double_semantics",
            "guard_fault_checked","guard_fault_refused","branch_fault_refused"].all scalar.contains do
      throw (IO.userError "incomplete scalar theorem selection")
    let runs ← roots "LoopReplay.lean"
    let loops ← roots "LoopSemantics.lean"
    let controls ← roots "FaultReplay.lean"
    unless ["countdown_checked","repeated_graph_run","repeated_graph_checked",
            "equiv_graph_run","equiv_graph_checked"].all runs.contains &&
           ["countdown_validated","repeated_validated","equiv_validated",
            "countdown_adequate","repeated_adequate","equiv_adequate",
            "countdown_semantics","repeated_semantics","equiv_semantics"].all loops.contains &&
           ["mul_fault_checked","mul_fault_refused","back_fault_checked","back_fault_refused"].all
             controls.contains do
      throw (IO.userError "incomplete loop or fault theorem selection")
    let recursion := #["CallContract","CallReplay","PairReplay","CallSemantics","CallFaults"]
    let results := (← recursion.mapM fun name => roots s!"{name}.lean").flatten
    unless ["recede_checked","bisect_graph_checked","split_graph_checked","recursive_equiv_checked",
            "recede_validated","bisect_validated","split_validated","recursive_equiv_validated",
            "recede_semantics","bisect_semantics","split_semantics","recursive_equiv_semantics",
            "rise_fault_checked","rise_fault_refused","field_fault_checked","field_fault_refused"].all
              results.contains do
      throw (IO.userError "incomplete recursive theorem selection")
    let views ← roots "ViewReplay.lean"
    unless views.contains "views_graph_checked" do
      throw (IO.userError "missing immutable library replay")
    let words ← roots "WordReplay.lean"
    unless ["width","mask","arithmetic","checked","inferred","andOr","neighbor","proved"].all
        (fun n => words.contains s!"WordReplay.{n}_linked") do
      throw (IO.userError "missing linked word refusal")
    check (base ++ #["KernelReplay","ScalarReplay","LoopReplay","LoopSemantics",
             "FaultReplay","ViewReplay","WordReplay"] ++ recursion)
      (names ++ pairs ++ scalar ++ runs ++ loops ++ controls ++ results ++ views ++ words)
  | _ => throw (IO.userError "usage: lean --run External.lean [--full-artifacts]")
