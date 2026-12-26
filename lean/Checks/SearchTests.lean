import Checks.Immutable
import Checks.Search

/- Run the Library decoder, consumer predicates and observer against the
   distribution. All four callers, both ordered swaps and the three OCV3
   points must agree with the independent interpretation in Search. -/
namespace Checks.Search
open Oath Oath.BIR Oath.BIR.Slice

private def lowerPin := "5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a"

-- A scalar Report has its own arithmetic prefix. Compare all three actual
-- statements and proof tables after moving the suffix behind machine.
private def reused (dir : System.FilePath) (g : Graph) : IO Unit := do
  let (m,ps) ← contract dir "midpoint_u32"
  let base := m.length - 3
  let slot := fun i => if i < base then i else 202 + (i-base)
  let leaf := g[8]!
  require "scalar prefix" (m.take base == g[0]!.spec.take base && ps.take (ps.length-3) ==
    g[0]!.proofs.take (ps.length-3))
  require "relocated midpoint_u32.ocp" (leaf.deps == [0] &&
    leaf.spec.dropLast == (m.drop base).map (Declaration.reloc slot) &&
    leaf.proofs == (ps.drop (ps.length-3)).map (List.map (Node.reloc slot)))

private def side (dir : System.FilePath) (upper alt : Bool) (name : String) : IO (List Nat × Linked) := do
  let bytes := (← Frame.readFile (dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat
  let g ← graph dir name
  let some l := Slice.linkRun bytes g (g.length-1) | throw (IO.userError s!"{name}: no linked search")
  let c := claim upper
  let w := request upper alt
  require s!"{name}: independent search validation" (c.validate w bytes g &&
    l.image.main.loop == some ⟨0,1,8,[0,1],[(2,false),(3,false)]⟩ &&
    g.map (·.spec.length) == [202,17,175,6,8,7,16,3,4,2] &&
    (g.map Graph.nodes).sum == (if alt then 42275 else 42451))
  unless alt do reused dir g
  require s!"{name}: wrong caller or witness" (!c.validate (request upper (!alt)) bytes g &&
    !c.validate {w with leaf := none} bytes g && !c.validate {w with witness := input [] 0} bytes g)
  for other in [claim (!upper),{c with domain := 397},{c with limit := c.reference},
      {c with condition := 395},{c with definitions := (319,Term.lam N Z) :: c.definitions}] do
    require s!"{name}: changed specification" (!other.validate w bytes g)
  for (a,b) in [(0,1),(0,2),(0,2^32-1),(2^31,2^32-1),(2^32-2,2^32-1)] do
    let [(id,q)] := l.image.leaves | throw (IO.userError "expected one scalar leaf")
    require s!"{name}: widened mean" (l.callee.id == some id &&
      runSteps q .contract 0 128 (start q (inputs a b)) == some (.normal ((a+b)/2)) &&
      l.callee.run a b == .returned ((a+b)/2))
  return (bytes,l)

private def observeBoth (upper : Bool) (a b : Linked) : IO Unit := do
  let high := 2^32-1
  for xs in [[],[0],[1,1],[0,0,1,2,2,3,high],[high,high],List.range 513,
      List.replicate 257 1,[high,0,1],[1,0,1,0],[4,2,1,0]] do
    for key in [0,1,2,3,255,512,high] do
      let args := input xs key
      let some (.normal n) := Views.outcome a.image args 2048
        | throw (IO.userError s!"search failed on {xs}, {key}")
      require "every search: safety, limit and all-domain substitution"
        (n ≤ xs.length && Views.outcome b.image args 2048 == some (.normal n) &&
          Views.familyResult a args 33 == .returned n && Views.familyResult b args 33 == .returned n)
      if ordered xs 0 then
        require "sorted: linear reference" (n == (meaning upper).reference args)
  -- Here the binary and linear positions really do disagree. The swap
  -- must still preserve the binary result on this unordered input.
  let unordered := input [high,0,1] 1
  require "outside the sortedness condition" (!(meaning upper).condition unordered &&
    (meaning upper).reference unordered == 0 &&
    Views.outcome a.image unordered 512 == some (.normal (if upper then 3 else 2)))

private def points (r : Runner) (dir : System.FilePath) : IO Unit := do
  let c := claim false
  let upper := request true false
  let (tie,g) ← Counter.check r dir "tie" lowerPin c upper (.mismatch 0 2) none (some 929983)
  let actual := (← Frame.readFile (dir / "upper.bir") 65536).data.toList.map UInt8.toNat
  require "tie uses the actual upper loop" (tie == actual &&
    !(claim true).validateCounter upper (.mismatch 0 2) tie g 1024)
  let empty := {upper with
    name := "example:example.missing_bounds".toList.map Char.toNat, witness := input [] 0}
  let _ ← Counter.check r dir "bounds" lowerPin c empty (.trap .bounds (some 4)) none (some 926322)
  let denied : Request := ⟨"example:example.binary_search_adjacent".toList.map Char.toNat,
    some ("example:example.adjacent".toList.map Char.toNat),input [1,1] 1⟩
  let (bytes,_) ← Counter.check r dir "adjacent" lowerPin c denied (.trap .requiresClause (some 13))
    (some (1,some 0)) (some 928605)
  let image ← Views.image bytes
  let [(_,leaf)] := image.leaves | throw (IO.userError "missing adjacent")
  require "adjacent accepts (0,1) and refuses (0,2)"
    (runSteps leaf .contract 0 128 (start leaf (inputs 0 1)) == some (.normal 0) &&
     runSteps leaf .contract 0 128 (start leaf (inputs 0 2)) == some .denied &&
     !c.validate denied bytes (← graph dir "lower"))

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  for (name,upper) in [("lower",false),("upper",true)] do
    let (a,p) ← side dir upper false name
    let (b,q) ← side dir upper true (name ++ "_alt")
    let g ← graph dir (name ++ "_swap")
    let ok := (claim upper).validateSwap (request upper false) (request upper true)
    require s!"{name}: both closures and their order" (ok a b g && !ok b a g && !ok b b g &&
      !ok a a g && !(claim (!upper)).validateSwap (request upper false) (request upper true) a b g &&
      sides g == some (9,11) && (g.map Graph.nodes).sum == 44159)
    for (i,j) in [(6,3),(7,2),(8,1),(9,0),(10,1),(11,0),(12,0)] do
      let bad := g.set i {g[i]! with proofs := g[i]!.proofs.set j [.con .zero]}
      raw r s!"{name}: damaged substitution {i}.{j}" bad false
    observeBoth upper p q
  points r dir
  IO.println "Checked lower and upper search, scalar proof relocation, both substitutions and three refutations"

end Checks.Search
