import Checks.Runner
import Oath.Examples

/- Test-only graph writer. Even deliberately bad local proofs receive
   fresh checksums, module bindings and graph digests by default. -/
namespace Checks
open Oath Oath.Term

private def put (out value : ByteArray) := uint out value.size ++ value

private def digest (tag : String) (ctx data : ByteArray) :=
  sha256 (put (put (put ByteArray.empty tag.toUTF8) ctx) data)

private def unknown := ByteArray.mk (Array.replicate 32 0)

def encodeGraph (g : Graph)
    (edit : Nat → ByteArray → ByteArray → ByteArray × ByteArray := fun _ s p => (s,p)) :
    ByteArray × ByteArray := Id.run do
  let mut s := uint (ByteArray.mk #[79,71,83,1]) g.length
  let mut p := uint ByteArray.empty g.length
  let mut ids : Array ByteArray := #[]
  for part in g do
    let (a,b) := encode part.spec part.proofs
    let (a,b) := edit ids.size a b
    let ctx := part.deps.foldl (fun c i => c ++ ids[i]?.getD unknown) ByteArray.empty
    let id := digest "oath.module.v1" ctx a
    s := put (uint (s ++ id) part.deps.length ++ ctx) a
    p := put (p ++ id) b ++ digest "oath.proof.v1" id b
    ids := ids.push id
  s := s ++ ids.back?.getD unknown
  return (s,ByteArray.mk #[79,71,80,1] ++ sha256 s ++ p)

private def pair (r : Runner) (label : String) (bytes : ByteArray × ByteArray)
    (expected : Bool) (badFrame := false) (reason := "") : IO Unit := do
  match Frame.decodeGraph bytes.1 bytes.2 with
  | .error msg => require s!"{label}, graph frame rejection: {msg}" (badFrame && !expected)
  | .ok g =>
    require s!"{label}, graph frame accepted" (!badFrame)
    require s!"{label}, graph round trip" (encodeGraph g == bytes)
    require s!"{label}, Lean graph verdict" (checkGraph Graph.maxFuel g == expected)
    require s!"{label}, graph zero fuel" (!checkGraph 0 g)
  r.cli label expected bytes badFrame reason true

def raw (r : Runner) (label : String) (g : Graph) (expected : Bool)
    (badFrame := false) (reason := "") : IO Unit := do
  require s!"{label}, graph syntax verdict" (checkGraph Graph.maxFuel g == expected)
  pair r label (encodeGraph g) expected badFrame reason

private def leaf (name : String) (deps : List Nat := []) : Segment :=
  ⟨deps,[⟨name,[.con .nat],none⟩],[[.con .zero]]⟩

private def corrupt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

private def graphFrames (r : Runner) : IO Unit := do
  let minimal := [leaf "n"]
  let (s,p) := encodeGraph minimal
  require "graph sizes" (s.size == 82 && p.size == 174)
  pair r "minimal graph" (s,p) true
  let repair := fun a => (a,p.extract 0 4 ++ sha256 a ++ p.extract 36 p.size)
  for i in [:s.size] do
    pair r s!"truncated OGS {i}" (repair (s.extract 0 i)) false true
  for i in [:p.size] do
    pair r s!"truncated OGP {i}" (s,p.extract 0 i) false true
  let pad := fun (a : ByteArray) (i : Nat) =>
    ((a.extract 0 i).push (128+a[i]!)).push 0 ++ a.extract (i+1) a.size
  for i in [4,37,38] do pair r "overlong OGS" (repair (pad s i)) false true
  for i in [36,69] do pair r "overlong OGP" (s,pad p i) false true
  for i in [0,3,4,5,37,38,39,45,50,81] do pair r s!"OGS byte {i}" (repair (corrupt s i)) false true
  for i in [0,3,4,36,37,69,70,74,109,141,142,173] do pair r s!"OGP byte {i}" (s,corrupt p i) false true
  pair r "trailing OGS" (repair (s.push 0)) false true
  pair r "trailing OGP" (s,p.push 0) false true
  let huge := p ++ ByteArray.mk (Array.replicate (Frame.maxGraphBytes-p.size-s.size) 0)
  pair r "exact byte limit, trailing data" (s,huge) false true "malformed graph"
  pair r "aggregate byte overflow" (s,huge.push 0) false true "cannot read regular file"
  -- The syntax bounds preclude a valid 512 KiB local frame. Pad inside
  -- the local payload and repair every digest. At the limit the nested
  -- reader must see the trailing data; one byte later the envelope fails.
  for n in [Frame.maxBytes,Frame.maxBytes+1] do
    for spec in [true,false] do
      let padded := encodeGraph minimal fun _ a b =>
        let payload := b.extract 36 (b.size-32)
        let extend := fun (x : ByteArray) k => x ++ ByteArray.mk (Array.replicate (n-k) 0)
        if spec then
          let s := extend a a.size
          (s,frame s payload)
        else (a,frame a (extend payload b.size))
      let label := s!"nested {if spec then "OCS" else "OCP"} at {n} bytes"
      let .error msg := Frame.decodeGraph padded.1 padded.2 | throw (IO.userError label)
      require label (msg == (if n > Frame.maxBytes then "invalid graph length"
        else if spec then "malformed statements" else "malformed proofs"))
      pair r label padded false true (if n > Frame.maxBytes then "malformed graph"
        else if spec then "malformed statements" else "malformed evidence")
  let g := Examples.diamond
  for fix in [false,true] do
    let bad := encodeGraph g fun i a b =>
      if i != 1 then (a,b) else
      let changed := corrupt b 4
      let data := changed.extract 0 (b.size-32)
      (a,if fix then data ++ sha256 data else changed)
    pair r "nested OCP with repaired proof ID" bad false true
      (if fix then "different statements" else "proof checksum mismatch")
  let (a,b) := encodeGraph [leaf "a",leaf "b" [0]]
  -- The two records have equal lengths. Each record is intact.
  let swap := b.extract 0 37 ++ b.extract 174 b.size ++ b.extract 37 174
  pair r "swapped evidence records" (a,swap) false true "mismatched module identity"
  let changed := encodeGraph [leaf "a",leaf "B" [0]]
  pair r "different graph" (changed.1,b) false true "graph digest mismatch"
  let two := encodeGraph [leaf "a",leaf "b",leaf "root" [0,1]]
  let other := encodeGraph [leaf "b",leaf "a",leaf "root" [0,1]]
  let root := fun (a : ByteArray) => a.extract (a.size-32) a.size
  require "ordered dependencies enter module identity" (root two.1 != root other.1)
  pair r "changed dependency order" (two.1,other.2) false true "graph digest mismatch"

private def scopes (r : Runner) : IO Unit := do
  let g := Examples.diamond
  raw r "non-monotone diamond" g true
  raw r "ambiguous labels in one module" [⟨[],(leaf "n").spec ++ (leaf "n").spec,
    [[.con .zero],[.con .zero]]⟩] false true
  raw r "empty graph" [] false true
  raw r "empty module" [⟨[],[],[]⟩] false true
  raw r "unreachable module" (g.set 5 {g[5]! with deps := [3]}) false true
  raw r "noncanonical topological order" (g.set 5 {g[5]! with deps := [4,3]}) false true
  raw r "duplicate module, different proof" (g.set 2 {g[1]! with proofs := [[.con .yes]]}) false true
  raw r "duplicate edge" (g.set 4 {g[4]! with deps := [1,1]}) false true
  for dep in [1,3,9999] do
    raw r "self, cycle or nonexistent dependency" (g.set 1 {g[1]! with deps := [dep]}) false true
  raw r "reordered imports change the cited type" (g.set 4 {g[4]! with deps := [1,2]})
    false false "term does not inhabit"
  let changed := g.set 1 {g[1]! with proofs := [[.con .yes]]}
  require "ill-typed dependency keeps graph" ((encodeGraph changed).1 == (encodeGraph g).1)
  raw r "repaired dependency" changed false false "1.token"
  raw r "opaque type" (g.set 0 ⟨[],[⟨"T",[.univ 0],none⟩],[[.con .nat]]⟩)
    false false "term does not inhabit"
  raw r "missing witness" (g.set 3 {g[3]! with proofs := []}) false false "proof count"
  raw r "surplus witness" (g.set 4 {g[4]! with proofs := g[4]!.proofs ++ [[.glob 0]]}) false false "proof count"
  -- The concatenated proof stream is unchanged. Module boundaries matter.
  raw r "shifted witnesses" ((g.set 2 {g[2]! with proofs := g[2]!.proofs ++ g[3]!.proofs}).set 3
    {g[3]! with proofs := []}) false false "proof count"
  for i in [1,2,3,0xffffffff] do
    for (role,c) in [("proof",{g[2]! with proofs := [[.glob i,.con .yes]]}),
        ("definition",⟨[0],[⟨"token",[.con .bool],some [.glob i,.con .yes]⟩],[]⟩),
        ("statement",⟨[0],[⟨"token",[.glob i,.con .bool],none⟩],[[.con .yes]]⟩)] do
      raw r s!"unused inaccessible {role} {i}" (g.set 2 c) false false "unbound variable"
  raw r "unused cycle" (g.set 2 {g[2]! with proofs := [[.app 0 0,.con .yes]]}) false
  raw r "universe overflow" (g.set 2 {g[2]! with proofs := [[.univ 32,.con .yes]]}) false
  raw r "last local index" (g.set 2 {g[2]! with proofs := [[.var 127,.con .yes]]}) true
  raw r "local index overflow" (g.set 2 {g[2]! with proofs := [[.var 128,.con .yes]]}) false

private def opacity (r : Runner) : IO Unit := do
  let n := con .nat
  let z := con .zero
  let one := con .succ ⋆ z
  let witness := glob 0
  let body := glob 1 ⋆ z
  let t := fun x => (emit x #[]).toList
  let make := fun value target => ([
    ⟨[],[⟨"witness",t n,none⟩],[t value]⟩,
    ⟨[0],[⟨"S",t (n ⇒' n),some (t (lam n witness))⟩],[]⟩,
    ⟨[1],[⟨"indirect",t (con .id ⋆ n ⋆ body ⋆ target),none⟩],[t (con .refl ⋆ n ⋆ witness)]⟩] : Graph)
  let a := encodeGraph (make z witness)
  let b := encodeGraph (make one witness)
  require "opaque proof is replaceable" (a.1 == b.1 && a.2 != b.2)
  pair r "opaque zero" a true
  pair r "opaque one" (a.1,b.2) true
  for v in [z,one] do
    for target in [z,one] do
      raw r "indirect opaque witness cannot reduce" (make v target) false false "term does not inhabit"

private def chainDeps (i : Nat) := if i == 0 then [] else [i-1]

private def limits (r : Runner) : IO Unit := do
  let chain := (List.range 16).map fun i => leaf s!"n{i}" (chainDeps i)
  raw r "depth 16" chain true
  raw r "longest path 17" (chain ++ [leaf "root" [0,15]]) false true
  let wide := ((List.range 31).map fun i =>
    leaf s!"n{i}" (List.range (if i < 16 then min i 8 else if i == 16 then 5 else 0))) ++
      [leaf "root" (List.range 31)]
  require "128 edges" ((wide.map (·.deps.length)).sum == 128)
  raw r "32 modules and 128 edges" wide true
  raw r "129 edges" (wide.set 16 (leaf "n16" (List.range 6))) false true
  raw r "33 modules" ((wide.set 16 (leaf "n16" (List.range 4))) ++ [leaf "extra" [31]]) false true
  let spec := fun count => (List.range count).map fun j => (⟨s!"n{j}",[.con .nat],none⟩ : Declaration)
  let zeros := fun n => List.replicate n (Node.con .zero)
  -- The graph still has room in all three over-limit cases.
  let single := fun n size => (⟨[],spec n,List.replicate n (zeros size)⟩ : Segment)
  raw r "512 local declarations" [single 512 1] true
  raw r "513 local declarations" [single 513 1] false true
  raw r "8192 nodes in one table" [single 1 8192] true
  raw r "8193 nodes in one table" [single 1 8193] false true
  let localMax := single 4 8191
  raw r "32768 local nodes" [localMax] true
  raw r "32769 local nodes" [{localMax with proofs := localMax.proofs.set 0 (zeros 8192)}] false true
  let full := (List.range 9).map fun i =>
    let count := if i < 8 then 480 else 256
    (⟨chainDeps i,spec count,List.replicate count (zeros 63)⟩ : Segment)
  let last := full[8]!
  raw r "4096 declarations and 262144 nodes" full true
  raw r "262145 nodes" (full.set 8 {last with proofs := last.proofs.set 255 (zeros 64)}) false true
  raw r "4097 declarations" (full.set 8 ⟨[7],spec 257,List.replicate 257 (zeros 1)⟩) false true
  let defs := fun i n => (⟨chainDeps i,(List.range 4).map (fun j =>
    ⟨s!"v{j}",[.con .nat],some (zeros (if j < 3 then 8191 else n))⟩),[]⟩ : Segment)
  raw r "shared arena exactly full" [defs 0 8191,defs 1 8011] true
  raw r "shared arena overflow" [defs 0 8191,defs 1 8012] false false "resource limit"

-- Lean ticks separately at declaration boundaries. These trees cost
-- 19*2^d - 13 in Lean. The Blood suite has its own exact-cost examples.
private def fuelLimits : IO Unit := do
  let first : Array Node := #[.con .nat,.var 1,.lam 0 1,.lam 0 2,.con .zero]
  let tree := fun depth => ((List.range depth).foldl (fun (a : Array Node) _ =>
    (a.push (.app 3 (a.size-1))).push (.app a.size (a.size-1))) first).toList
  let expensive := fun i ones zeros =>
    let ds := [16,15,12,11,9,8,5] ++ List.replicate ones 1 ++ List.replicate zeros 0
    (⟨chainDeps i,(List.range ds.length).map (fun j => ⟨s!"v{j}",[.con .nat],none⟩),ds.map tree⟩ : Segment)
  let g := (List.range 8).map (fun i => expensive i 1 59)
  let balance := fun g => Segments.remainingGraph .start (Graph.layout g) Graph.maxFuel
  require "Lean exactly 2000000" (balance (g.take 1) == some 14000000)
  require "Lean 2000001 local" (!checkGraph Graph.maxFuel [expensive 0 2 55])
  require "Lean exactly 16000000" (Graph.admissible g && balance g == some 0)
  let over := (g.set 7 (expensive 7 2 54)) ++ [leaf "last" [7]]
  require "Lean 16000001 aggregate" (Graph.admissible over && !checkGraph Graph.maxFuel over)
  require "Lean oversized graph fuel" (!checkGraph 16000001 [leaf "n"])

def graphTests (r : Runner) : IO Unit := do
  graphFrames r
  scopes r
  opacity r
  limits r
  fuelLimits
  IO.println "Checked modular framing, reachability, slot permutations, opaque replacement and graph limits"

def graphFuel (r : Runner) (name : String) (g : Graph) (cost : Nat)
    (s p : System.FilePath) : IO Unit := do
  let remaining := Segments.remainingGraph .start (Graph.layout g) Graph.maxFuel
  require s!"{name}: fuel" (remaining == some (Graph.maxFuel-cost) &&
    checkGraph cost g && !checkGraph (cost-1) g)
  if let some (lean,_) := r.executables then
    for (fuel,code) in [(cost,0),(cost-1,1)] do
      let out ← IO.Process.output {cmd := lean, args := #["--dag",s.toString,p.toString,"--fuel",toString fuel]}
      require s!"{name}: CLI fuel {fuel}" (out.exitCode == code &&
        (if code == 0 then out.stdout.startsWith "CHECKED" else out.stderr.startsWith "REJECTED (checker)"))

def graphCorpus (r : Runner) (dir : System.FilePath) : IO Unit := do
  for (name,count,cost) in [("unsigned",6,118376),("mergesort",8,219544),("index",22,895940),
      ("examples",23,905541),("combined",27,1003600),("compute",14,1079494),
      ("transfer",16,320650),("views",25,923175),("primes",15,475342),("words",15,407692),
      ("trial",9,1130608),("sieve",12,1223090),("packed",17,2499609),("trial-packed",21,2968067),
      ("double",4,333995),("repeated",6,402754),("equiv",8,417621),
      ("bisect",8,444367),("split",8,458461),("bisect-split",11,539899),
      ("lower",10,1431431),("lower_alt",10,1425064),("lower_swap",13,1480384),
      ("upper",10,1424159),("upper_alt",10,1417792),("upper_swap",13,1473112),
      ("first_diff",6,1117087)] do
    let s := dir / s!"{name}.ogs"
    let p := dir / s!"{name}.ogp"
    let bytes ← Frame.graphFiles s p
    pair r name bytes true
    let .ok g := Frame.decodeGraph bytes.1 bytes.2 | throw (IO.userError name)
    let ns := (g.map Graph.nodes).sum
    require s!"{name}: module count" (g.length == count)
    if name == "combined" then require name (ns == 33502 && (g.map (·.spec.length)).sum == 365)
    if ["words","primes","trial","sieve","packed","trial-packed"].contains name then
      let (nodes,decls,edits) := match name with
        | "words" => (17272,235,[(14,0,"narrow_small"),(14,3,"one_hot"),(14,4,"shr_one"),
            (14,11,"zip_bit"),(14,14,"set_bit"),(14,20,"test_bit"),(14,21,"band_fold"),(14,22,"bor_fold")])
        | "primes" => (17610,235,[(14,4,"sorted_factors"),(14,14,"exact_factor"),
            (14,17,"skip_composite"),(14,19,"adjacent_multiples"),(14,20,"prime_step")])
        | "trial" => (25332,304,[(6,2,"found"),(6,5,"trial_progress"),(7,1,"trial_total"),
            (8,0,"entry_"),(8,1,"live_")])
        | "packed" => (40983,416,[(6,14,"set_bit"),(7,6,"distinct_parity"),(8,3,"advance_odd"),
            (9,3,"location"),(9,4,"same_location"),(9,5,"addr_ok"),(11,0,"clear_test"),
            (11,2,"paint_here"),(11,3,"paint_other"),(13,11,"write_bit"),(14,2,"writing"),
            (14,3,"strike_progress"),(15,1,"odd_progress"),(15,2,"packed_total"),(16,0,"entry_"),(16,1,"live_")])
        | "trial-packed" => (45201,443,[(8,0,"entry_"),(8,1,"live_"),(19,0,"entry_"),
            (19,1,"live_"),(20,0,"equiv_")])
        | _ => (30161,342,[(6,3,"put_here"),(6,4,"put_other"),(6,9,"skip_row"),(7,1,"in_bounds"),
            (7,4,"scan_total"),(8,7,"write_byte"),(9,4,"mark_total"),(10,2,"sieve_total"),
            (11,0,"entry_"),(11,1,"live_")])
      require name (ns == nodes && (g.map (·.spec.length)).sum == decls)
      for (part,idx,role) in edits do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged {name} {role}" (encodeGraph bad) false false s!"{part}.{role}"
    if name == "views" then
      require name (ns == 33924 && (g.map (·.spec.length)).sum == 394)
      for (idx,role) in [(0,"narrow_exact"),(1,"words_all"),(2,"read_at"),(3,"read_fits"),(4,"midpoint_call")] do
        let bad := g.set 24 {g[24]! with proofs := g[24]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged views {role}" (encodeGraph bad) false false s!"24.{role}"
    if name == "compute" then
      require name (ns == 18574 && (g.map (·.spec.length)).sum == 169)
      let bad := g.set 13 {g[13]! with proofs := g[13]!.proofs.set 1 [Node.con .zero]}
      pair r "wrong million witness" (encodeGraph bad) false false "13.squares_million"
    if name == "transfer" then
      require name (ns == 15524 && (g.map (·.spec.length)).sum == 230)
      for (part,idx,role) in [(14,4,"14.loop_total"),(14,6,"14.substitute"),(15,0,"15.moving"),
          (15,2,"15.admitted_transfer"),(15,3,"15.transfer_identity"),(15,4,"15.exhausted")] do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged loop lemma {role}" (encodeGraph bad) false false role
    if name == "double" then
      require name (ns == 14785 && g.map (·.spec.length) == [202,2,4,2] &&
        g.map Segment.deps == [[],[0],[1],[1,2]])
      for (part,idx,role) in [(2,2,"2.sum_ok"),(3,0,"3.entry_"),(3,1,"3.live_")] do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged frozen {role}" (encodeGraph bad) false false role
    if name == "repeated" then
      require name (ns == 16867 && g.map (·.spec.length) == [202,2,17,4,9,2] &&
        g.map Segment.deps == [[],[0],[0],[1],[1,2,3],[1,2,4]])
      for (part,idx,role) in [(2,4,"2.loop_total"),(4,2,"4.progress"),(5,0,"5.entry_"),(5,1,"5.live_")] do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged linked loop {role}" (encodeGraph bad) false false role
    if name == "equiv" then
      require name (ns == 17409 && g.map (·.spec.length) == [202,2,17,4,9,2,2,1] &&
        g.map Segment.deps == [[],[0],[0],[1],[1,2,3],[1,2,4],[1,3],[1,2,5,6]])
      for (part,idx,role) in [(2,5,"2.constant_run"),(2,6,"2.substitute"),(5,0,"5.entry_"),
          (5,1,"5.live_"),(6,0,"6.entry_"),(6,1,"6.live_"),(7,0,"7.equiv_")] do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged substitution {role}" (encodeGraph bad) false false role
    if name == "bisect" || name == "split" then
      require name (ns == (if name == "bisect" then 18633 else 18653) &&
        g.map Segment.deps == [[],[0],[0],[2],[1],[1,4],[1,2,3,5],[1,2,3,6]])
      for (part,idx,role) in [(3,6,"3.rec_bound"),(3,7,"3.rec_total"),(7,0,"7.entry_"),(7,1,"7.live_")] do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged recursive {name} {role}" (encodeGraph bad) false false role
    if name == "bisect-split" then
      require name (ns == 20317 && g.map (·.spec.length) == [202,2,17,21,4,7,10,2,12,2,1] &&
        g[10]!.deps == [1,2,3,7,9])
      for (part,idx,role) in [(3,2,"3.bind_ok"),(7,0,"7.entry_"),(7,1,"7.live_"),
          (9,0,"9.entry_"),(9,1,"9.live_"),(10,0,"10.equiv_")] do
        let bad := g.set part {g[part]! with proofs := g[part]!.proofs.set idx [Node.con .zero]}
        pair r s!"damaged recursive substitution {role}" (encodeGraph bad) false false role
    graphFuel r name g cost s p
    -- The shared addition proof has all its integrity fields regenerated.
    let forged := g.set 0 {g[0]! with proofs := [Node.con .zero] :: g[0]!.proofs.tail}
    let bad := encodeGraph forged
    require s!"{name}: changed evidence only" (bad.1 == bytes.1 && bad.2 != bytes.2)
    pair r s!"{name}: damaged dependency" bad false false "0.zero_add"
    IO.println s!"Checked {name} graph: {count} modules / {ns} nodes / {cost} Lean fuel"

end Checks
