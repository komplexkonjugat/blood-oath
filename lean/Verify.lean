import Std

/- Run from lean/ with the pinned toolchain. Always check the universal
   results and bounded kernel examples. A proof directory adds compiled
   replays and independent BIR validation. The last argument enables CLI
   comparisons with Blood. Concrete kernel replays are opt-in. -/

private def run (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, env, stdin := .null }
  let status ← child.wait
  unless status == 0 do throw (IO.userError s!"{cmd} {args} exited {status}")

private def standalone (dir : System.FilePath) : IO Unit := do
  let mut count := 0
  let mut graphs := 0
  for file in ← dir.readDir do
    let dag := file.path.extension == some "ogs"
    if !dag && file.path.extension != some "ocs" then continue
    let evidence := file.path.withExtension (if dag then "ogp" else "ocp")
    let args := (if dag then #["--dag"] else #[]) ++ #[file.path.toString,evidence.toString]
    -- Start a separate process with no inherited program search path.
    let cmd : IO.Process.SpawnArgs := {
      cmd := ".lake/build/bin/oath-replay", args, inheritEnv := false,
      env := #[("PATH",some "/nonexistent")] }
    let ok ← IO.Process.output cmd
    unless ok.exitCode == 0 && ok.stdout.startsWith "CHECKED" do
      throw (IO.userError s!"standalone replay of {file.fileName}: {ok.stderr}")
    let empty ← IO.Process.output {cmd with args := args ++ #["--fuel","0"]}
    unless empty.exitCode == 1 && empty.stderr.startsWith "REJECTED (checker)" do
      throw (IO.userError s!"unexpected zero-fuel verdict for {file.fileName}")
    let over ← IO.Process.output {cmd with args := args ++ #["--fuel",if dag then "16000001" else "2000001"]}
    unless over.exitCode == 2 && over.stderr.startsWith "Usage:" do
      throw (IO.userError "over-budget request should be a usage error")
    if dag then graphs := graphs + 1 else count := count + 1
  unless count == 24 do throw (IO.userError s!"expected 24 exported modules, got {count}")
  unless graphs == 27 do throw (IO.userError s!"expected 27 exported graphs, got {graphs}")
  IO.println s!"Standalone Lean CLI checked {count} modules and {graphs} graphs and refused all zero-fuel replays"

-- Each reduction unit gets a fresh process. Lean's allocator cap is
-- independent of the measured peak resident set (GNU time, in KiB).
private def kernelUnit (name : String) (dir : Option String := none) : IO Unit :=
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "rss"
    IO.println s!"Kernel replay: {name}"
    run "lake" #["env","/usr/bin/time","-o",path.toString,"-f","%M",
      "lean","-DwarningAsError=true","-s","131072","-j","1","-M","4096",
      "-o",s!".lake/build/lib/lean/{name}.olean",s!"{name}.lean"] #[("OATH_PROOFS",dir)]
    let some peak := (← IO.FS.readFile path).trimAscii.toString.toNat?
      | throw (IO.userError s!"missing peak RSS for {name}")
    unless 0 < peak && peak < 3670016 do
      throw (IO.userError s!"{name}: expected peak RSS below 3.5 GiB, got {peak} KiB")
    IO.println s!"{name}: peak RSS {peak} KiB"

def main (args : List String) : IO Unit := do
  let opts := args.takeWhile (·.startsWith "--")
  let args := args.drop opts.length
  let full := opts.contains "--full-artifacts"
  unless opts.all (["--external","--full-artifacts"].contains ·) && opts == opts.eraseDups &&
      args.length ≤ 2 && !(args.any (·.startsWith "-")) && (!full || !args.isEmpty) do
    throw (IO.userError "usage: lean --run Verify.lean [--external] [--full-artifacts] [PROOFS_DIR [BLOOD_OATH]] (full replay requires PROOFS_DIR)")
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throw (IO.userError "use the pinned Lean 4.37.1 release")
  run "lake" #["clean"]
  run "lake" #["build","Oath","Oath.Examples","Checks.Views","oath-replay","oath-tests"]
  run "lake" #["env","lean","-DwarningAsError=true","-M","4096","Audit.lean"]
  kernelUnit "Refusal"
  if let some dir := args.head? then standalone dir
  run ".lake/build/bin/oath-tests" args.toArray
  if full then
    for name in ["Replay","ChunkReplay","LinkReplay","MachineReplay","KernelReplay","ScalarReplay",
                  "LoopReplay","LoopSemantics","FaultReplay","CallContract","CallReplay",
                  "PairReplay","CallSemantics","CallFaults","ViewPrefix","ViewTrace",
                  "ViewAccess","ViewReplay","WordReplay"] do
      kernelUnit name args.head?
  if opts.contains "--external" then
    let mode := if full then #["--full-artifacts"] else #[]
    run "lean" (#["-DwarningAsError=true","--run","External.lean"] ++ mode)
