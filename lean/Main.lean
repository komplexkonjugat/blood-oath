import Oath.GraphFrame

open Oath

private def replay (ocs ocp : String) (fuel : Nat) : IO UInt32 := do
  let spec ← Frame.readFile ocs
  let evidence ← Frame.readFile ocp
  match Frame.decode spec evidence with
  | .error msg =>
    IO.eprintln s!"REJECTED (frame): {msg}"
    return 1
  | .ok (m,ps) =>
    if checkModule fuel m ps then
      IO.println s!"CHECKED {ocs}: {m.length} declarations, {ps.length} opaque proofs"
      return 0
    IO.eprintln "REJECTED (checker): ill-formed, type mismatch or exhausted budget"
    return 1

private def replayGraph (ogs ogp : String) (fuel : Nat) : IO UInt32 := do
  let (s,p) ← Frame.graphFiles ogs ogp
  match Frame.decodeGraph s p with
  | .error msg =>
    IO.eprintln s!"REJECTED (frame): {msg}"
    return 1
  | .ok g =>
    if checkGraph fuel g then
      let count := (g.map (·.spec.length)).sum
      IO.println s!"CHECKED {ogs}: {g.length} modules, {count} declarations"
      return 0
    IO.eprintln "REJECTED (checker): ill-formed graph, type mismatch or exhausted budget"
    return 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--dag",ogs,ogp] => return ← replayGraph ogs ogp Graph.maxFuel
    | ["--dag",ogs,ogp,"--fuel",n] =>
      if let some fuel := n.toNat? then
        if fuel ≤ Graph.maxFuel then return ← replayGraph ogs ogp fuel
    | [ocs,ocp] => return ← replay ocs ocp 2000000
    | [ocs,ocp,"--fuel",n] =>
      if let some fuel := n.toNat? then
        if fuel ≤ 2000000 then return ← replay ocs ocp fuel
    | _ => pure ()
    IO.eprintln "Usage: oath-replay FILE.ocs FILE.ocp [--fuel N] (0 ≤ N ≤ 2000000)"
    IO.eprintln "       oath-replay --dag FILE.ogs FILE.ogp [--fuel N] (0 ≤ N ≤ 16000000)"
    return 2
  catch e =>
    IO.eprintln s!"REJECTED (file): {e}"
    return 2
