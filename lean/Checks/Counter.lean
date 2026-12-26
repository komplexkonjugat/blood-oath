import Checks.Graph
import Oath.BIR.SliceCounter

/- The consumer chooses the point and the expected failure independently.
   Read the OCV3 envelope, compare the typed header, replay its raw graph
   and validate the pointwise statements against the actual Library BIR.
   Source/image identity is checked by Blood on linked replay. -/
namespace Checks.Counter
open Oath Oath.BIR Oath.BIR.Slice

private def trapName : Trap → String
  | .bounds => "bounds_check"
  | .requiresClause => "requires_violation"
  | .ensuresClause => "ensures_violation"
  | .overflow => "integer_overflow"
  | .divisionByZero => "division_by_zero"

private def word (n : Nat) : Wire.Read Unit := do
  guard ((← Wire.uint (2^64-1)) = n)

private def argument (a : Arg) : Wire.Read Unit := do
  guard a.valid
  match a with
  | .u32 n => Wire.expect 0; word n
  | .u64 n => Wire.expect 1; word n
  | .view size xs =>
    match size with
    | none => Wire.expect 2
    | some n => Wire.expect 3; word n
    word xs.length
    xs.forM word

private def header (claim : String) (result : Ty) (xs : Inputs) (observed : Failure)
    (clause : Option (Nat × Origin)) : Wire.Read Unit := do
  guard ((← Wire.text) = claim.toList.map Char.toNat)
  let impl ← Wire.text
  guard (impl.length = 64 && impl.all fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102))
  match result with
  | .u32 => Wire.expect 0
  | .u64 => Wire.expect 1
  | _ => failure
  match observed with
  | .mismatch expected actual =>
    Wire.expect 0
    word expected
    word actual
  | .trap k i =>
    Wire.expect 1
    guard ((← Wire.text) = (trapName k).toList.map Char.toNat)
    Wire.expect 0 -- entry, including calls blamed on the caller
    guard ((← Wire.opt Wire.uint) = i)
  guard ((← Wire.opt (do pure (← Wire.uint,← Wire.opt Wire.uint))) = clause)
  word xs.length
  xs.forM argument

private def field (b : ByteArray) (i cap : Nat) : Option (ByteArray × Nat) := do
  let (n,j) ← Frame.uintAt b i cap
  guard (n > 0 ∧ j+n ≤ b.size)
  return (b.extract j (j+n),j+n)

def decode (b : ByteArray) (claim : String) (result : Ty) (xs : Inputs) (observed : Failure)
    (clause : Option (Nat × Origin) := none) : Option Graph := do
  guard (39 ≤ b.size ∧ b.size ≤ Frame.maxGraphBytes)
  let data := b.extract 0 (b.size-32)
  guard (data.extract 0 4 == "OCV3".toUTF8 && sha256 data == b.extract data.size b.size)
  let (h,j) ← field data 4 16384
  let ((),[]) ← (header claim result xs observed clause).run (h.data.toList.map UInt8.toNat) | none
  let (s,k) ← field data j Frame.maxGraphBytes
  let (p,l) ← field data k Frame.maxGraphBytes
  guard (l = data.size)
  let .ok g := Frame.decodeGraph s p | none
  guard (encodeGraph g == (s,p))
  return g

def check (r : Runner) (dir : System.FilePath) (name claim : String) (spec : Spec)
    (point : Request) (observed : Failure) (clause : Option (Nat × Origin) := none)
    (fuel : Option Nat := none) :
    IO (List Nat × Graph) := do
  let record ← Frame.readFile (dir / s!"{name}.ocv") Frame.maxGraphBytes
  let bytes := (← Frame.readFile (dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat
  let some g := decode record claim spec.result point.witness observed clause
    | throw (IO.userError s!"{name}: invalid OCV3 envelope")
  raw r s!"{name}: pointwise proof" g true
  if let some cost := fuel then
    let s := r.dir / "point.ogs"
    let p := r.dir / "point.ogp"
    let frames := encodeGraph g
    IO.FS.writeBinFile s frames.1
    IO.FS.writeBinFile p frames.2
    graphFuel r name g cost s p
  let other := match observed with
    | .mismatch want got => Failure.mismatch (want+1) got
    | .trap k i => .trap k (some (i.getD 0 + 1))
  let accept := fun b => (decode b claim spec.result point.witness observed clause).isSome
  let data := record.extract 0 (record.size-32)
  let repair := fun b => b ++ sha256 b
  let some (_,j) := Frame.uintAt data 4 16384 | throw (IO.userError "missing header")
  let wrongType := data.set! (j+130) (data[j+130]! ^^^ 1)
  require s!"{name}: OCV3 header" ((decode record claim spec.result point.witness other clause).isNone &&
    (decode record claim spec.result [] observed clause).isNone &&
    (decode record "" spec.result point.witness observed clause).isNone &&
    (decode record claim spec.result point.witness observed (some (99,none))).isNone)
  for bad in [record.extract 0 (record.size-1),record.set! data.size (record[data.size]! ^^^ 1),
              repair (data.push 0),repair (data.set! 3 50),repair wrongType,
              repair (data.set! 4 0),repair (data.extract 0 (data.size-1))] do
    require s!"{name}: OCV3 malformed or corrupted" (!accept bad)
  require s!"{name}: independent counterexample"
    (spec.validateCounter point observed bytes g 1024 && !spec.validate point bytes g &&
      !spec.validateCounter point observed bytes g 0 && !spec.validateCounter point other bytes g 1024 &&
      !spec.validateCounter {point with name := []} observed bytes g 1024)
  let last := g.length-1
  let root := g[last]!
  for j in [:root.proofs.length] do
    let bad := g.set last {root with proofs := root.proofs.set j [.con .zero]}
    raw r s!"{name}: damaged point proof {j}" bad false
  return (bytes,g)

end Checks.Counter
