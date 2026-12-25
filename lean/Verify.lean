import Std

/- Run from lean/ with the pinned toolchain. A distribution is optional;
   the last argument enables comparisons with the Blood executable. -/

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
  unless graphs == 13 do throw (IO.userError s!"expected 13 exported graphs, got {graphs}")
  IO.println s!"Standalone Lean CLI checked {count} modules and {graphs} graphs and refused all zero-fuel replays"

def main (args : List String) : IO Unit := do
  let external := args.head? == some "--external"
  let args := if external then args.tail else args
  if args.length > 2 then
    throw (IO.userError "usage: lean --run Verify.lean [--external] [PROOFS_DIR [BLOOD_OATH]]")
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throw (IO.userError "use the pinned Lean 4.37.1 release")
  run "lake" #["clean"]
  run "lake" #["build","Oath","Oath.Examples","oath-replay","oath-tests"]
  run "lake" #["env","lean","-DwarningAsError=true","Audit.lean"]
  if let some dir := args.head? then standalone dir
  run ".lake/build/bin/oath-tests" args.toArray
  if let some dir := args.head? then
    for name in ["Replay","ChunkReplay","LinkReplay","MachineReplay","KernelReplay","ScalarReplay",
                  "LoopReplay","LoopSemantics","FaultReplay","CallContract","CallReplay",
                  "PairReplay","CallSemantics","CallFaults"] do
      IO.println s!"Kernel replay: {name}"
      run "lake" #["env","lean","-DwarningAsError=true","-s","131072","-j","1","-M","4096",
        "-o",s!".lake/build/lib/lean/{name}.olean",s!"{name}.lean"] #[("OATH_PROOFS",some dir)]
  if external then
    let mode := if args.isEmpty then #[] else #["--artifacts"]
    run "lean" (#["-DwarningAsError=true","--run","External.lean"] ++ mode)
