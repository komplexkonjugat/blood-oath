import Oath.GraphFrame

/- The native fault-injection test regenerates these two local frames
   with the sum guard removed from both roots. Reuse the real imports and
   subject labels. The graph writer recomputes all integrity fields. -/
namespace Checks
open Oath

private def unhex (s : String) : IO ByteArray := do
  let bytes := s.toUTF8
  let digit := fun (c : UInt8) => if c ≤ 57 then c-48 else c-87
  unless !s.isEmpty && bytes.size % 2 == 0 &&
      s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "invalid hexadecimal test frame")
  let mut result := ByteArray.empty
  for i in [:bytes.size:2] do
    result := result.push (16 * digit bytes[i]! + digit bytes[i+1]!)
  return result

def guardFaultTables : IO (Oath.Module × List Terms) := do
  let [s,p,""] := (← IO.FS.readFile "Checks/guard-fault.hex").splitOn "\n"
    | throw (IO.userError "expected two test frames")
  let .ok data := Frame.decode (← unhex s) (← unhex p)
    | throw (IO.userError "invalid guard-fault frames")
  unless data.1.map Declaration.name == ["entry","live"] && data.2.length == 2 do
    throw (IO.userError "expected two guard-fault roles")
  return data

def guardFault (g : Graph) (data : Oath.Module × List Terms) : Graph :=
  let root := g.getLast?.getD default
  let spec := data.1.zipWith (fun d orig => {d with name := orig.name}) root.spec
  g.dropLast ++ [{root with spec, proofs := data.2}]

-- Swap the two targets of the actual midpoint entry terminator. Match
-- the whole branch including the weights and absent loop origin. The
-- injected translator reads those two targets in reverse, yielding the
-- original, well-typed certificate under the new subject in Blood.
def flipBranch : List Nat → List Nat
  | 1::2::1::11::1::144::78::1::0::rest => 1::2::11::1::1::144::78::1::0::rest
  | x::xs => x :: flipBranch xs
  | [] => []

end Checks
