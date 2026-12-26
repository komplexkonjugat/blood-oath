import Oath.GraphFrame
import Checks.Claims

/- The native fault-injection test regenerates these two local frames
   with the sum guard removed from both roots. Reuse the real imports and
   subject labels. The graph writer recomputes all integrity fields. -/
namespace Checks
open Oath

def unhex (s : String) : IO ByteArray := do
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

-- The native tests also re-elaborate both of these test specifications
-- and the two roles under the actual subject. Only the image-dependent
-- role names are normalized. Supply the actual distributed libraries.
def faultGraph (g : Graph) (name : String) : IO Graph := do
  let [s,p,t,q,""] := (← IO.FS.readFile s!"Checks/{name}-fault.hex").splitOn "\n"
    | throw (IO.userError s!"expected four {name} frames")
  let .ok (spec,[]) := Frame.decode (← unhex s) (← unhex p)
    | throw (IO.userError s!"invalid {name} specification")
  let .ok (root,ps) := Frame.decode (← unhex t) (← unhex q)
    | throw (IO.userError s!"invalid {name} root")
  unless spec.map Declaration.name == ["D","S"] && root.map Declaration.name == ["entry","live"] do
    throw (IO.userError s!"expected {name} roles")
  let some base := g[0]? | throw (IO.userError "missing machine")
  let first := [base,Segment.mk [0] spec []]
  let paint := name == "words/neighbor" || name == "words/proved"
  if name == "mul" || (name.startsWith "words/" && !paint) then return first ++ [⟨[1],root,ps⟩]
  let some loops := g[2]? | throw (IO.userError "missing loop library")
  if name == "back" || name.startsWith "owned/" || paint then return first ++ [loops,⟨[1,2],root,ps⟩]
  let some recursive := g[3]? | throw (IO.userError "missing recursion library")
  return first ++ [loops,recursive,⟨[1,2,3],root,ps⟩]

def faultBytes (name : String) : IO (List Nat) := do
  let s ← IO.FS.readFile s!"Checks/{name}-bir.hex"
  return (← unhex s.trimAscii.toString).data.toList.map UInt8.toNat

-- Repack the checked x+x instruction as x*x, preserving its origin
-- and both operand registers. Match the return as well as the operation.
def squareBytes : List Nat → List Nat
  | 0::1::0::5::2::1::0::0::1::0::0::3::2::1::0::rest =>
    0::1::0::5::2::1::2::0::1::0::0::3::2::1::0::rest
  | x::xs => x :: squareBytes xs
  | [] => []

open Oath.BIR Oath.Term

def squareClaim : Frozen :=
  ⟨doubleClaim.name,lam N (glob 194 ⋆ ♯0),lam N (glob 127 ⋆ ♯0 ⋆ ♯0),5⟩

def zeroClaim : Frozen :=
  ⟨repeatedClaim.name,lam N (glob 37 ⋆ ♯0 ⋆ numeral 1),lam N Z,1⟩

def pointClaim (name : String) (x answer : Nat) : Frozen :=
  ⟨("oath_input:demo." ++ name).toList.map Char.toNat,
    lam N (glob 37 ⋆ ♯0 ⋆ numeral x),lam N (numeral answer),x⟩

def riseClaim : Frozen :=
  ⟨"oath_input:demo.rise".toList.map Char.toNat,squareClaim.domain,
    lam N (plus (numeral 1) ♯0),5⟩

def fieldClaim : Frozen :=
  ⟨"oath_input:demo.field".toList.map Char.toNat,squareClaim.domain,lam N (numeral 1),5⟩

def riseRun (guarded : Bool) : Computation :=
  let sum := Expr.add (.input 0) (.input 2)
  let ret := Calls.Path.yield sum (.lit 0)
  .calls ⟨false,.call (.input 0) (.yield (.input 0) (.lit 0)),
    .branch (.eq (.input 0) (.lit 0)) (.yield (.lit 1) (.lit 0))
      (.call (.lit 0) (if guarded then .guard (.fits .i64 sum) ret else ret)),none⟩

def fieldRun (high : Bool) : Computation :=
  .calls ⟨true,.call (.input 0) (.yield (.input high.toNat) (.lit 0)),
    .branch (.eq (.input 0) (.lit 0)) (.yield (.lit 1) (.lit 2))
      (.call (.lit 0) (.yield (.input 0) (.input 1))),none⟩

def doubleRun (guarded : Bool) : Computation :=
  let x := Expr.add (.input 0) (.input 0)
  .scalar (if guarded then .guard (.fits .i64 x) (.returned x) else .returned x)

def squareRun (guarded : Bool) : Computation :=
  let v := Expr.mul (.input 0) (.input 0)
  .scalar (if guarded then .guard (.fits .i64 v) (.returned v) else .returned v)

def repeatedRun (stale : Bool) : Computation :=
  let i := Expr.add (.field 1) (.lit 1)
  let a := Expr.add (.field 2) (.lit 2)
  .loop ⟨[(1,.num),(2,.num)],.resume [(1,.num (.lit 0)),(2,.num (.lit 0))],
    .branch (.lt (.field 1) (.input 0))
      (.guard (.fits .i64 i) (.guard (.fits .i64 a)
        (.resume [(1,.num i),(2,.num (if stale then .field 2 else a))])))
      (.returned (.field 2))⟩

-- Verify exactly which reconstruction changed. In particular neither
-- refusal can be explained by an invalid envelope or a different D or S.
def faultMatches (bytes : List Nat) (c : Frozen) (g : Graph) (real bad : Computation) :=
  let m := Graph.statements g
  (linkRun .frozen bytes).any fun (p,t) =>
    t == real && bad.fueled == real.fueled && bad.recursive == real.recursive &&
    Frozen.libraries g t.fueled t.recursive && pinned m && signedPins m && t.extensions m 204 &&
    c.rootsAt g m (g.length-1) p bad

-- Swap the two targets of the actual midpoint entry terminator. Match
-- the whole branch including the weights and absent loop origin. The
-- injected translator reads those two targets in reverse, yielding the
-- original, well-typed certificate under the new subject in Blood.
def flipBranch : List Nat → List Nat
  | 1::2::1::11::1::144::78::1::0::rest => 1::2::11::1::1::144::78::1::0::rest
  | x::xs => x :: flipBranch xs
  | [] => []

end Checks
