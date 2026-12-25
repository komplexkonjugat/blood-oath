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
  unless names.size >= 87 &&
      ["Oath.action_replace","Oath.action_up","Oath.Red.betaMany","Oath.Ty.appMany",
       "Oath.checkModule_sound","Oath.consistency","Oath.module_consistency",
       "Oath.extension_consistency","Oath.checkModule_prefixes","Oath.Red.opaqueSlot",
       "Oath.Segments.chain","Oath.Term.reloc_sub","Oath.Embedding.opaque","Oath.table_reloc",
       "Oath.table_bound","Oath.Ty.relocate","Oath.Derives.relocate","Oath.Graph.imported_iff",
       "Oath.Graph.imported_at","Oath.Graph.statement_at","Oath.Graph.root_reaches",
       "Oath.Graph.slot_injective","Oath.LocalTables.counts","Oath.Segments.chainRelocated",
       "Oath.Segments.chainGraph","Oath.Segments.afterBlock","Oath.checkGraph_sound",
       "Oath.checkGraph_zero","Oath.checkGraph_prefixes","Oath.checkGraph_binding","Oath.checkGraph_opaque",
       "Oath.Examples.diamond_derivable","Oath.Examples.diamond_sibling",
       "Oath.Examples.diamond_dependency","Oath.Examples.diamond_reordered"].all names.contains do
    throw (IO.userError "incomplete formal theorem selection")
  match args with
  | [] => check #["Oath","Oath.Examples"] names
  | ["--artifacts"] =>
    let pairs ← roots "KernelReplay.lean"
    unless pairs.size >= 30 && ["paths_derivable","flags_derivable","halves_derivable","unsigned_derivable",
            "execution_derivable","bridge_derivable","midpoint_derivable",
            "midpoint_u32_derivable","iteration_derivable","scan_derivable","unsigned_graph_run",
            "unsigned_graph_derivable","unsigned_graph_refused","double_graph_run",
            "double_graph_checked","double_graph_derivable"].all pairs.contains do
      throw (IO.userError "incomplete artifact theorem selection")
    check #["Oath","Oath.Examples","KernelReplay"] (names ++ pairs)
  | _ => throw (IO.userError "usage: lean --run External.lean [--artifacts]")
