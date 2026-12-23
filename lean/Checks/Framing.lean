import Checks.Runner

namespace Checks
open Oath

private def natClaim : Declaration := ⟨"n",[.con .nat],none⟩

-- module_tests.sample_module: delta reduction, an opaque citation, and
-- changes to the specification that must invalidate an old certificate
-- even when the changed statement is definitionally equal to the old one.
private def ordered (r : Runner) : IO Unit := do
  let eq := fun x => [Node.con .id,.con .nat,x,.con .zero,.app 0 1,.app 4 2,.app 5 3]
  let refl := [Node.con .refl,.con .nat,.con .zero,.app 0 1,.app 3 2]
  let value : Declaration := ⟨"value",[.con .nat],some [.con .zero]⟩
  let law : Declaration := ⟨"law",eq (.glob 0),none⟩
  let reuse : Declaration := ⟨"reuse",eq (.con .zero),none⟩
  let m := [value,law,reuse]
  let ps := [refl,[.glob 1]]
  r.raw "closed citation" true m ps
  r.raw "opaque zero" false [{value with definition := none},law,reuse] ([.con .zero] :: ps)
  for bad in [[],[refl],[refl,refl,refl],[[.con .zero],refl],[[.app 0 0],refl]] do
    r.raw "wrong number or type of proofs" false m bad
  let (s,p) := encode m [refl,refl]
  r.check "both by reflexivity" true (s,p)
  for other in [[value,{law with statement := reuse.statement},reuse],
                [{value with name := "renamed"},law,reuse]] do
    let updated := encode other [refl,refl]
    r.check "changed but true" true updated
    r.check "old certificate" false (updated.1,p) true
  let body := p.extract 36 (p.size - 32)
  for i in [:s.size] do
    let cut := s.extract 0 i
    r.check s!"truncated module {i}" false (cut,frame cut body) true
  for i in [:p.size] do
    r.check s!"truncated evidence {i}" false (s,p.extract 0 i) true
  for i in [:body.size] do
    r.check s!"reframed partial proofs {i}" false (s,frame s (body.extract 0 i)) true

private def labels (r : Runner) (ocs body : ByteArray) : IO Unit := do
  -- The expected alphabet is over bytes, independent of String decoding.
  for i in [:256] do
    let first := (65 ≤ i && i ≤ 90) || (97 ≤ i && i ≤ 122) || i == 95
    let rest := first || (48 ≤ i && i ≤ 57)
    let s := ocs.set! 6 i.toUInt8
    r.check s!"first byte {i}" first (s,frame s body) (!first)
    let s := ((ocs.extract 0 7).set! 5 2).push i.toUInt8 ++ ocs.extract 7 ocs.size
    r.check s!"second byte {i}" rest (s,frame s body) (!rest)
  let longest := "abcdefghijklmnopqrstuvwxyz_0123456789_ABCDEFGHIJKLMNOPQRSTUVWXYZ"
  require "64-byte label" (longest.utf8ByteSize == 64)
  r.raw "longest label" true [{natClaim with name := longest}] [[.con .zero]]
  for name in ["",longest ++ "a","n a","n\t","n\n","n:","nλ","1n","λ","é","a₁","_٣","Ｂ"] do
    require "ASCII-only AST" (!validLabel name)
    r.raw "invalid label" false [{natClaim with name}] [[.con .zero]] true
  r.raw "duplicate names" false [natClaim,natClaim] [[.con .zero],[.con .zero]] true
  require "duplicate labels in AST" (!checkModule 2000000 [natClaim,natClaim] [[.con .zero],[.con .zero]])

private def budgets (r : Runner) : IO Unit := do
  let full := (List.range 512).map fun i => {natClaim with name := s!"n{i}"}
  r.raw "last declaration" true full (List.replicate 512 [.con .zero])
  r.raw "declaration overflow" false (natClaim :: full) [] true
  r.raw "proof count overflow" false full (List.replicate 513 [.con .zero]) true
  let zeros := fun n => List.replicate n (Node.con .zero)
  let four := full.take 4
  r.raw "last aggregate node" true four (List.replicate 4 (zeros 8191))
  r.raw "aggregate overflow" false four (zeros 8192 :: List.replicate 3 (zeros 8191)) true
  -- module_tests.full_module: 5 statements, one definition, 32,762 proof
  -- nodes. The extra node is inside a table that still fits by itself.
  let base : Declaration := ⟨"z",[.con .nat],some [.con .zero]⟩
  let m := base :: four
  let exact := List.replicate 3 (zeros 8192) ++ [zeros 8186]
  let over := List.replicate 3 (zeros 8192) ++ [zeros 8187]
  require "proof_budget exact" (bounded m exact && !bounded m over && !checkModule 2000000 m over)
  r.raw "exact proof_budget" true m exact
  r.raw "proof_budget plus one" false m over true "malformed evidence"
  r.raw "oversize proof table" false [natClaim] [zeros 8193] true
  r.raw "oversize definition" false [{base with definition := some (zeros 8193)}] [] true
  -- framing_tests: fill the entire statement budget. The last definition
  -- needs both β (the identity) and δ (slot zero) to check.
  let body : Terms := [.con .nat,.var 0,.lam 0 1,.glob 0,.app 2 3,.con .refl,.app 5 0,.app 6 4]
  let claim : Terms := [.con .id,.con .nat,.con .zero,.app 0 1,.app 3 2,.app 4 2]
  let defs := (List.range 4).map fun i =>
    {base with name := s!"zero{i}", definition := some (zeros (if i < 3 then 8191 else 8177))}
  let last : Declaration := ⟨"end",claim,some body⟩
  let all := defs ++ [last]
  require "full transparent module" (bounded all [] && !bounded all [[.con .zero]])
  r.raw "full prefix with conversion" true all []
  r.raw "no remaining proof budget" false all [[.con .zero]] true
  r.raw "statement overflow" false (defs ++ [{last with statement := .con .zero :: claim}]) [] true
  let wide := (pack ByteArray.empty [.app 0xffffffff 0xffffffff]).size - 1
  require "worst-case sizes" (wide == 11 && 6 + 512 * 70 + 32768 * wide ≤ Frame.maxBytes &&
    70 + 512 * 2 + 32768 * wide ≤ Frame.maxBytes)
  let (s,p) := encode [natClaim] [[.con .zero]]
  let huge := ByteArray.mk (Array.replicate (Frame.maxBytes+1) 0)
  r.check "oversized OCS file" false (huge,p) true
  r.check "oversized OCP file" false (s,huge) true

def framing (r : Runner) : IO Unit := do
  let ocs := ByteArray.mk #[79,67,83,1,1,1,110,1,5,0,0]
  let body := ByteArray.mk #[1,1,5,1]
  let ocp := frame ocs body
  require "canonical minimal pair" (encode [natClaim] [[.con .zero]] == (ocs,ocp))
  r.check "minimal file" true (ocs,ocp)
  for i in [:ocs.size] do
    let s := ocs.extract 0 i
    r.check s!"truncated OCS {i}" false (s,frame s body) true
  for i in [:ocp.size] do
    r.check s!"truncated OCP {i}" false (ocs,ocp.extract 0 i) true
  for i in [:body.size] do
    r.check s!"reframed partial table {i}" false (ocs,frame ocs (body.extract 0 i)) true
  let overlong := fun (a : ByteArray) (i : Nat) =>
    ((a.extract 0 i).push (a[i]! + 128)).push 0 ++ a.extract (i+1) a.size
  for i in [4,5,7,8,9,10] do
    let s := overlong ocs i
    r.check s!"overlong OCS {i}" false (s,frame s body) true
  for i in [:body.size] do
    r.check s!"overlong OCP {i}" false (ocs,frame ocs (overlong body i)) true
  for x in [body.push 0,ByteArray.mk #[1,1,5,25],ByteArray.mk #[1,1,7,0],
      ByteArray.mk #[1,0],ByteArray.mk #[1,129,64],ByteArray.mk #[1,1,0,128,128,128,128,16],
      ByteArray.mk #[1,1,6,128,0],uint (ByteArray.mk #[1]) (2^64-1)] do
    r.check "reframed malformed proof" false (ocs,frame ocs x) true
  for s in [ocs.push 0,ocs.set! 8 7,ocs.set! 9 25,ocs.set! 10 2,ocs.set! 7 0,
      (ocs.set! 10 1).push 0,uint (ocs.extract 0 7) 8193,uint (ocs.extract 0 4) 513] do
    r.check "reframed malformed statement" false (s,frame s body) true
  for version in [0,2,49,255] do
    let s := ocs.set! 3 version
    let p := (ocp.extract 0 (ocp.size-32)).set! 3 version
    r.check "wrong OCS version" false (s,frame s body) true
    r.check "wrong OCP version" false (ocs,p ++ sha256 p) true
  r.check "wrong subject" false (ocs.set! 6 109,ocp) true
  r.check "bad checksum" false (ocs,ocp.set! 39 2) true
  ordered r
  labels r ocs body
  budgets r
  IO.println "Checked canonical integers, tags, all label bytes, digests, truncations and budgets"

end Checks
