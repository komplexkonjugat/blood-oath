import Oath.GraphFrame

/- Test-only writer and differential runner. Candidate frames are constructed
   independently of the reader, even when they contain deliberate errors. -/
namespace Checks
open Oath

def require (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"failed: {name}")

def uint (out : ByteArray) (i : Nat) : ByteArray := Id.run do
  let mut n := i
  let mut b := out
  for _ in [:10] do
    if n < 128 then return b.push n.toUInt8
    b := b.push (128 + (n % 128).toUInt8)
    n := n / 128
  return b

def pack (out : ByteArray) (t : Terms) := t.foldl (fun b n =>
  let b := b.push n.ctorIdx.toUInt8
  match n with
  | .con c => b.push c.ctorIdx.toUInt8
  | .var i | .glob i | .univ i => uint b i
  | .app i j | .pi i j | .lam i j => uint (uint b i) j) (uint out t.length)

def frame (ocs body : ByteArray) : ByteArray :=
  let payload := ByteArray.mk #[79,67,80,1] ++ sha256 ocs ++ body
  payload ++ sha256 payload

def encode (m : Oath.Module) (ps : List Terms) : ByteArray × ByteArray := Id.run do
  let mut b := uint (ByteArray.mk #[79,67,83,1]) m.length
  for d in m do
    b := pack (uint b d.name.utf8ByteSize ++ d.name.toUTF8) d.statement
    b := match d.definition with
      | none => b.push 0
      | some t => pack (b.push 1) t
  return (b,frame b (ps.foldl pack (uint ByteArray.empty ps.length)))

structure Runner where
  dir : System.FilePath
  executables : Option (String × String)
  count : IO.Ref Nat

def Runner.cli (r : Runner) (label : String) (expected : Bool)
    (pair : ByteArray × ByteArray) (badFrame : Bool) (reason : String) (dag : Bool) : IO Unit := do
  if let some (lean,blood) := r.executables then
    let s := r.dir / (if dag then "test.ogs" else "test.ocs")
    let p := r.dir / (if dag then "test.ogp" else "test.ocp")
    IO.FS.writeBinFile s pair.1
    IO.FS.writeBinFile p pair.2
    let oversized := if dag then decide (pair.1.size + pair.2.size > Frame.maxGraphBytes)
      else pair.1.size > Frame.maxBytes || pair.2.size > Frame.maxBytes
    let code := if oversized then 2 else if expected then 0 else 1
    let args := (if dag then #["--dag"] else #[]) ++ #[s.toString,p.toString]
    let cli ← IO.Process.output { cmd := lean, args }
    let stage := if oversized then "file" else if badFrame then "frame" else "checker"
    require s!"{label}, Lean CLI exit {cli.exitCode}: {cli.stdout} {cli.stderr}"
      (cli.exitCode == code && (if expected then cli.stdout.startsWith "CHECKED"
        else cli.stderr.startsWith s!"REJECTED ({stage})"))
    let out ← IO.Process.output { cmd := blood, args := #["proof","replay"] ++ args }
    let verdict := if expected then "REPLAYED" else "REJECTED"
    require s!"{label}, Blood exit {out.exitCode}: {out.stdout} {out.stderr}"
      (out.exitCode == code && out.stdout.startsWith verdict &&
       (expected || out.stdout.contains "[kernel]" == !badFrame) &&
       (reason.isEmpty || out.stdout.contains reason))
  r.count.modify (· + 1)

def Runner.check (r : Runner) (label : String) (expected : Bool)
    (pair : ByteArray × ByteArray) (badFrame := false) (reason := "") : IO Unit := do
  match Frame.decode pair.1 pair.2 with
  | .error msg => require s!"{label}, unexpected frame rejection: {msg}" (badFrame && !expected)
  | .ok (m,ps) =>
    require s!"{label}, frame accepted" (!badFrame)
    require s!"{label}, byte-for-byte round trip" (encode m ps == pair)
    require s!"{label}, Lean verdict" (checkModule 2000000 m ps == expected)
    require s!"{label}, zero fuel" (!checkModule 0 m ps)
  r.cli label expected pair badFrame reason false

def Runner.raw (r : Runner) (name : String) (expected : Bool)
    (m : Oath.Module) (ps : List Terms) (badFrame := false) (reason := "") : IO Unit :=
  r.check name expected (encode m ps) badFrame reason

def emit : Term → Array Node → Array Node
  | .var i, a => a.push (.var i)
  | .con c, a => a.push (.con c)
  | .univ i, a => a.push (.univ i)
  | .glob i, a => a.push (.glob i)
  | .pi A B, a =>
    let l := emit A a
    let b := emit B l
    b.push (.pi (l.size-1) (b.size-1))
  | .lam A B, a =>
    let l := emit A a
    let b := emit B l
    b.push (.lam (l.size-1) (b.size-1))
  | .app A B, a =>
    let l := emit A a
    let b := emit B l
    b.push (.app (l.size-1) (b.size-1))

def Runner.term (r : Runner) (name : String) (ok : Bool) (A t : Term) (reason := "") : IO Unit :=
  r.raw name ok [⟨"law",(emit A #[]).toList,none⟩] [(emit t #[]).toList] false reason

def Runner.computes (r : Runner) (name : String) (A x y : Term) (ok := true) : IO Unit :=
  r.term name ok (.con .id ⋆ A ⋆ x ⋆ y) (.con .refl ⋆ A ⋆ y)
    (if ok then "" else "term does not inhabit the declared type")

end Checks
