import Oath.Frame
import Oath.Examples

/- Run standalone, or give the release proofs directory and optionally
   the Blood executable. Both checkers then receive the *same* bytes. -/
open Oath Oath.Term

private def require (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"failed: {name}")

/- Test-only writer. The SHA-256 values are recomputed after every edit. -/
private def uint (out : ByteArray) (i : Nat) : ByteArray := Id.run do
  let mut n := i
  let mut b := out
  for _ in [:5] do
    if n < 128 then return b.push n.toUInt8
    b := b.push (128 + (n % 128).toUInt8)
    n := n / 128
  return b

private def pack (out : ByteArray) (t : Terms) := t.foldl (fun b n =>
  let b := b.push n.ctorIdx.toUInt8
  match n with
  | .con c => b.push c.ctorIdx.toUInt8
  | .var i | .glob i | .univ i => uint b i
  | .app i j | .pi i j | .lam i j => uint (uint b i) j) (uint out t.length)

private def frame (ocs body : ByteArray) : ByteArray :=
  let payload := ByteArray.mk #[79,67,80,1] ++ sha256 ocs ++ body
  payload ++ sha256 payload

private def encode (m : Oath.Module) (ps : List Terms) : ByteArray × ByteArray := Id.run do
  let mut b := uint (ByteArray.mk #[79,67,83,1]) m.length
  for d in m do
    b := pack (uint b d.name.utf8ByteSize ++ d.name.toUTF8) d.statement
    b := match d.definition with
      | none => b.push 0
      | some t => pack (b.push 1) t
  return (b,frame b (ps.foldl pack (uint ByteArray.empty ps.length)))

private structure Runner where
  dir : System.FilePath
  blood : Option String

private def Runner.check (r : Runner) (label : String) (expected : Bool)
    (pair : ByteArray × ByteArray) (badFrame := false) : IO Unit := do
  match Frame.decode pair.1 pair.2 with
  | .error msg => require s!"{label}, unexpected frame rejection: {msg}" (badFrame && !expected)
  | .ok (m,ps) =>
    require s!"{label}, frame accepted" (!badFrame)
    require s!"{label}, Lean verdict" (checkModule 2000000 m ps == expected)
    require s!"{label}, zero fuel" (!checkModule 0 m ps)
  if let some cmd := r.blood then
    let s := r.dir / "test.ocs"
    let p := r.dir / "test.ocp"
    IO.FS.writeBinFile s pair.1
    IO.FS.writeBinFile p pair.2
    let out ← IO.Process.output { cmd, args := #["proof","replay",s.toString,p.toString] }
    let code := if expected then 0 else 1
    let verdict := if expected then "REPLAYED" else "REJECTED"
    require s!"{label}, Blood exit {out.exitCode}: {out.stdout} {out.stderr}"
      (out.exitCode == code && out.stdout.startsWith verdict)

private def Runner.raw (r : Runner) (name : String) (expected : Bool)
    (m : Oath.Module) (ps : List Terms) (badFrame := false) : IO Unit :=
  r.check name expected (encode m ps) badFrame

private def emit : Term → Array Node → Array Node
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

private def Runner.term (r : Runner) (name : String) (ok : Bool) (A t : Term) : IO Unit :=
  r.raw name ok [⟨"law",(emit A #[]).toList,none⟩] [(emit t #[]).toList]

private def rawTests (r : Runner) : IO Unit := do
  let n := con .nat
  let z := con .zero
  let b := con .bool
  let t := con .yes
  let u := univ 0
  let refl := con .refl ⋆ n ⋆ z
  let id := con .id ⋆ n ⋆ z
  r.raw "definition and opaque reuse" true Examples.spec Examples.evidence
  r.raw "opaque delta" false (Examples.spec ++ [Examples.unfoldOpaque])
    (Examples.evidence ++ [Examples.evidence[2]!])
  r.raw "missing proof" false Examples.spec Examples.evidence.tail
  r.raw "surplus proof" false Examples.spec (Examples.evidence ++ [[.con .zero]])
  r.term "noncumulative" false (univ 1) n
  r.term "not a type" false z z
  r.term "free variable" false n (var 0)
  r.term "self reference" false n (glob 0)
  r.term "contradiction" false (con .id ⋆ b ⋆ t ⋆ con .no) (con .refl ⋆ b ⋆ t)
  r.term "Π maximum" true (univ 1) (u ⇒' ♯0)
  r.term "predicative Π" false u (u ⇒' ♯0)
  r.term "predicative Σ" false u (con .sigma ⋆ u ⋆ lam u ♯0)
  r.term "predicative Id" false u (con .id ⋆ u ⋆ n ⋆ n)
  r.term "capture avoidance" true (u ⇒' ♯0 ⇒' n ⇒' ♯2) (lam u (lam ♯0 (lam n ♯1)))
  r.term "captured argument" false (u ⇒' ♯0 ⇒' n ⇒' ♯2) (lam u (lam ♯0 (lam n ♯0)))
  for i in [0,1,2,30,31] do
    r.term "universe self-typing" false (univ i) (univ i)
    if i < 31 then r.term "universe successor" true (univ (i+1)) (univ i)
  for c in [.boolElim,Prim.boolElim1] do
    let choose := con c ⋆ lam b u ⋆ n
    r.term "Boolean motive level" (c == .boolElim1) u (choose ⋆ b ⋆ t)
    r.term "bad ignored Boolean branch" false u (choose ⋆ z ⋆ t)
  let list := con .list ⋆ n
  let empty := con .empty ⋆ n
  for c in [.listElim,Prim.listElim1] do
    let recursor := con c ⋆ n ⋆ lam list u ⋆ n
    let step := fun x => lam n (lam list (lam u x))
    r.term "list motive level" (c == .listElim1) u (recursor ⋆ step n ⋆ empty)
    r.term "bad ignored list step" false u (recursor ⋆ step z ⋆ empty)
    r.term "wrong list parameter" false u (recursor ⋆ step n ⋆ (con .empty ⋆ b))
  let j := con .idElim ⋆ n ⋆ z
  r.term "based J" true n (j ⋆ lam n (lam (id ⋆ ♯0) n) ⋆ z ⋆ z ⋆ refl)
  r.term "fixed J endpoint" false n (j ⋆ lam n (lam (id ⋆ z) n) ⋆ z ⋆ z ⋆ refl)
  r.term "wrong J endpoint" false n (j ⋆ lam n (lam (id ⋆ ♯0) n) ⋆ z ⋆ (con .succ ⋆ z) ⋆ refl)
  r.term "large J motive" false u (j ⋆ lam n (lam (id ⋆ ♯0) u) ⋆ n ⋆ z ⋆ refl)
  r.term "large Nat motive" false u (con .natElim ⋆ lam n u ⋆ n ⋆ lam n (lam u ♯0) ⋆ z)
  let vec := con .vector ⋆ n
  let motive := fun x => lam n (lam (vec ⋆ ♯0) x)
  let branch := fun x => lam n (lam n (lam (vec ⋆ ♯1) (lam x ♯0)))
  let elim := con .vecElim ⋆ n
  let small := elim ⋆ motive n ⋆ z ⋆ branch n
  r.term "vector base" true n (small ⋆ z ⋆ (con .nil ⋆ n))
  r.term "ignored vector index" false n (small ⋆ (con .succ ⋆ z) ⋆ (con .nil ⋆ n))
  r.term "wrong vector parameter" false n (small ⋆ z ⋆ (con .nil ⋆ b))
  r.term "large vector motive" false u (elim ⋆ motive u ⋆ n ⋆ branch u ⋆ z ⋆ (con .nil ⋆ n))
  let pair := con .pair ⋆ n ⋆ lam n n ⋆ z ⋆ z
  r.term "wrong projection family" false b (con .second ⋆ n ⋆ lam n b ⋆ pair)
  r.term "wrong projection type" false b (con .first ⋆ b ⋆ lam b n ⋆ pair)
  let claim : Oath.Module := [⟨"n",[.con .nat],none⟩]
  for bad in [Node.glob 0,.glob 0xffffffff,.app 0 0,.pi 0 1,.lam 1 0,.univ 32,.var 0xffffffff] do
    r.raw "ignored invalid proof edge" false claim [[bad,.con .zero]]
    r.raw "ignored invalid statement edge" false [⟨"n",[bad,.con .nat],none⟩] [[.con .zero]]
    r.raw "ignored invalid definition edge" false [⟨"n",[.con .nat],some [bad,.con .zero]⟩] []
  -- The second occurrence of Succ #0 is under a Boolean binder.
  let shared : Terms := [.con .nat,.con .bool,.con .zero,.con .succ,.var 0,
    .app 3 4,.lam 0 5,.lam 1 5,.pi 0 0,.pi 1 0,.lam 9 2,.lam 8 10,.app 11 6,.app 12 7]
  r.raw "shared syntax under different domains" false claim [shared]
  let deep := (List.range 128).foldl (fun a i => a ++ [Node.app i i]) [.con .zero]
  r.raw "shared DAG depth" false claim [deep]
  IO.println "Checked raw syntax, universe, computation, scope and opacity cases"

private def framing (r : Runner) : IO Unit := do
  let ocs := ByteArray.mk #[79,67,83,1,1,1,110,1,5,0,0]
  let body := ByteArray.mk #[1,1,5,1]
  let ocp := frame ocs body
  r.check "minimal file" true (ocs,ocp)
  for i in [:ocs.size] do
    let s := ocs.extract 0 i
    require "truncated statements" (Frame.decode s (frame s body)).toOption.isNone
  for i in [:ocp.size] do
    require "truncated proofs" (Frame.decode ocs (ocp.extract 0 i)).toOption.isNone
  let overlong := fun (a : ByteArray) (i : Nat) =>
    ((a.extract 0 i).push (a[i]! + 128)).push 0 ++ a.extract (i+1) a.size
  for i in [4,5,7,8,9] do
    let s := overlong ocs i
    r.check "overlong OCS" false (s,frame s body) true
  for i in [:body.size] do
    r.check "overlong OCP" false (ocs,frame ocs (overlong body i)) true
  for x in [body.push 0,ByteArray.mk #[1,1,5,25],ByteArray.mk #[1,1,7,0],
      ByteArray.mk #[1,0],ByteArray.mk #[1,129,64],ByteArray.mk #[1,1,0,128,128,128,128,16]] do
    r.check "reframed malformed proof" false (ocs,frame ocs x) true
  for s in [ocs.push 0,ocs.set! 6 127,ocs.set! 6 255,ocs.set! 6 48,ocs.set! 10 2] do
    r.check "reframed malformed statement" false (s,frame s body) true
  r.check "wrong subject" false (ocs.set! 6 109,ocp) true
  r.check "bad checksum" false (ocs,ocp.set! 39 2) true
  let duplicate : Declaration := ⟨"n",[.con .nat],none⟩
  r.raw "duplicate names" false [duplicate,duplicate] [[.con .zero],[.con .zero]] true
  let full := (List.range 512).map fun i => {duplicate with name := s!"n{i}"}
  r.raw "last declaration" true full (List.replicate 512 [.con .zero])
  r.raw "declaration overflow" false (duplicate :: full) [] true
  let four := full.take 4
  let proof := List.replicate 8191 (Node.con .zero)
  r.raw "last aggregate node" true four (List.replicate 4 proof)
  r.raw "aggregate overflow" false four ((.con .zero :: proof) :: List.replicate 3 proof) true
  IO.println "Checked framing, canonical integers, digests and size limits"

private def forgeries : List (String × List String) := [
  ("counter_sorts",["multiplicity","insertion_ties","injected","merge_length","merge_ties"]),
  ("counter_search",["lower_prefix","upper_suffix","first_equal","strict_step","empty_gap",
    "comparison_bound","honest_count"]),
  ("counter_index",["all_matches"])]

private def corpus (r : Runner) (dir : System.FilePath) : IO Unit := do
  for name in ["paths","foundations","sorting","search","index","access","ties","probes",
      "examples","counter_sorts","counter_search","counter_index"] do
    let s ← Frame.readFile (dir / s!"{name}.ocs")
    let p ← Frame.readFile (dir / s!"{name}.ocp")
    r.check name true (s,p)
    let .ok (m,ps) := Frame.decode s p | throw (IO.userError name)
    let (a,b) := encode m ps
    require s!"{name}: byte-for-byte round trip" (a == s && b == p)
    IO.println s!"Checked {name}: {m.length} declarations / {ps.length} proofs"
    for (root,claims) in forgeries do
      if root != name then continue
      let some (⟨E,valid⟩,left) := (checkDecls [] .start m ps).run 2000000
        | throw (IO.userError "prefix check failed")
      for claim in claims do
        let goal := m.findIdx (·.name == claim)
        let actual := m.findIdx (·.name == "actual_" ++ claim)
        let some d := E[actual]? | throw (IO.userError claim)
        require claim (goal < m.length && m.any (·.name == "refute_" ++ claim))
        -- Insist on a genuine mismatch with enough gas, even for counter_index.
        let some (.miss,_) := (equal E (valid.valid .start) maxDepth d.ty (glob goal)).run left
          | throw (IO.userError s!"expected a conversion mismatch: {claim}")
        r.raw claim false (m ++ [⟨"mistaken",[.glob goal],none⟩]) (ps ++ [[.glob actual]])
  IO.println "Rejected 13 mistaken claims with matching subject and checksum"

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  if args.length > 2 then throw (IO.userError "usage: oath-tests [PROOFS_DIR [BLOOD_OATH]]")
  let r : Runner := ⟨dir,args[1]?⟩
  rawTests r
  framing r
  if let some path := args.head? then corpus r path
  if r.blood.isSome then IO.println "Lean and Blood verdicts agree"
