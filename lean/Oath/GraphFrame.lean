import Oath.Frame
import Oath.Graph

/- The reader checks integrity against a separately selected OGS1
   graph. Only checkGraph can establish a derivation. No source path,
   import environment or slot mapping comes from the evidence stream. -/
namespace Oath.Frame

def maxGraphBytes := 4194304

def graphFiles (statements evidence : System.FilePath) : IO (ByteArray × ByteArray) := do
  let s ← readFile statements maxGraphBytes
  let p ← readFile evidence (maxGraphBytes-s.size)
  return (s,p)

private structure Stream where
  bytes : ByteArray
  pos : Nat

private def Stream.count (s : Stream) (limit : Nat) : Except String (Nat × Stream) := do
  let some (n,pos) := uintAt s.bytes s.pos limit | throw "invalid graph length"
  return (n,{s with pos})

private def Stream.take (s : Stream) (n : Nat) : Except String (ByteArray × Stream) := do
  let stop := s.pos+n
  if stop > s.bytes.size then throw "truncated graph"
  return (s.bytes.extract s.pos stop,{s with pos := stop})

private def Stream.frame (s : Stream) : Except String (ByteArray × Stream) := do
  let (n,s) ← s.count maxBytes
  s.take n

-- Only tags, concatenated dependency identifiers and individual
-- OCS/OCP frames occur here. All are shorter than 2^21 bytes.
private def sized (b : ByteArray) : ByteArray :=
  let n := b.size
  let lo := (n % 128).toUInt8
  let mid := ((n / 128) % 128).toUInt8
  let len := if n < 128 then #[lo] else if n < 16384 then #[128+lo,mid]
             else #[128+lo,128+mid,(n / 16384).toUInt8]
  ByteArray.mk len ++ b

private def identity (tag : String) (ctx data : ByteArray) :=
  sha256 (sized tag.toUTF8 ++ sized ctx ++ sized data)

def decodeGraph (ogs ogp : ByteArray) : Except String Graph := do
  if ogs.size + ogp.size > maxGraphBytes then throw "graph byte limit exceeded"
  unless ogs.extract 0 4 == ByteArray.mk #[79,71,83,1] do throw "expected OGS1"
  unless ogp.extract 0 4 == ByteArray.mk #[79,71,80,1] do throw "expected OGP1"
  unless ogp.extract 4 36 == sha256 ogs do throw "graph digest mismatch"
  let (n,s) ← Stream.count ⟨ogs,4⟩ Graph.maxModules
  let (m,p) ← Stream.count ⟨ogp,36⟩ n
  unless n > 0 && n == m do throw "invalid graph record count"
  let mut spec := s
  let mut proof := p
  let mut ids : Array ByteArray := #[]
  let mut scopes := []
  let mut parts := []
  let mut edges := Graph.maxEdges
  let mut decls := Graph.maxDeclarations
  let mut nodes := Graph.maxNodes
  for i in [:n] do
    let (id,s) ← spec.take 32
    let (claimed,p) ← proof.take 32
    unless id == claimed && !ids.contains id do throw "duplicate or mismatched module identity"
    let (k,s) ← s.count (min edges i)
    edges := edges-k
    let (ctx,s) ← s.take (32*k)
    let mut reversed := []
    for j in [:k] do
      let parent := ctx.extract (32*j) (32*(j+1))
      let some d := ids.findIdx? (· == parent) | throw "expected earlier dependency"
      if reversed.contains d then throw "duplicate dependency"
      reversed := d :: reversed
    let deps := reversed.reverse
    let scope := Graph.next scopes deps
    if scope.depth > Graph.maxImportDepth then throw "graph depth limit exceeded"
    if i+1 == n && scope.imports != List.range i then throw "invalid graph order or reachability"
    scopes := scopes ++ [scope]
    let (ocs,s) ← s.frame
    unless id == identity "oath.module.v1" ctx ocs do throw "module identity mismatch"
    let (ocp,p) ← p.frame
    let (pid,p) ← p.take 32
    unless pid == identity "oath.proof.v1" id ocp do throw "proof identity mismatch"
    let (localSpec,witnesses) ← decode ocs ocp decls nodes
    let part : Segment := ⟨deps,localSpec,witnesses⟩
    decls := decls - localSpec.length
    nodes := nodes - Graph.nodes part
    parts := part :: parts
    ids := ids.push id
    spec := s
    proof := p
  let (root,s) ← spec.take 32
  unless ids.back? == some root do throw "graph root mismatch"
  unless s.pos == ogs.size && proof.pos == ogp.size do throw "trailing graph bytes"
  return parts.reverse

end Oath.Frame
