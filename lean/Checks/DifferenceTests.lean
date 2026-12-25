import Checks.Difference
import Checks.Immutable

namespace Checks.Difference
open Oath Oath.BIR Oath.BIR.Slice

private def pin := "a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a"

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes := (← Frame.readFile (dir / "first_diff.bir") 65536).data.toList.map UInt8.toNat
  let g ← graph dir "first_diff"
  let some l := Slice.linkRun bytes g (g.length-1)
    | throw (IO.userError "missing two-slice loop")
  let good := request false
  let bug := request true
  require "first_diff: both captures, one counter, no leaf"
    (claim.validate good bytes g && l.image.leaves.isEmpty &&
      l.image.main.loop == some ⟨0,1,10,[0,1],[(2,false)]⟩ &&
      g.map (·.spec.length) == [202,17,175,5,14,2] && (g.map Graph.nodes).sum == 37096)
  let failAt := Failure.mismatch 1 2
  let (broken,point) ← Counter.check r dir "first_diff_bug" pin claim bug failAt none (some 934870)
  require "first_diff: one-sided comparison cannot use a valid proof"
    (!claim.validate bug broken g && !claim.validateCounter good failAt bytes point 1024 &&
      !claim.validateCounter bug failAt broken g 1024)
  -- The bound occurs in the positive postcondition. A wrong reference
  -- value already refutes exactness independently of any upper bound.
  let bound := {claim with limit := 398}
  require "first_diff: bound required by entry, independent of mismatch"
    (!bound.validate good bytes g && bound.validateCounter bug failAt broken point 1024)
  for other in [{claim with domain := 397},{claim with condition := 396},{claim with reference := 395},
      {claim with definitions := (394,Term.lam lists (Term.lam lists Z)) :: claim.definitions}] do
    require "first_diff: original domain, condition and structural reference"
      (!other.validate good bytes g && !other.validateCounter bug failAt broken point 1024)
  for xs in [input [1,2] [1,3],input [1] [3,1,2],input [] [1,3,1,2]] do
    require "first_diff: preserve order and slice boundaries"
      (!claim.validate {good with witness := xs} bytes g &&
       !claim.validateCounter {bug with witness := xs} failAt broken point 1024)
  for (i,j) in [(4,3),(4,7),(4,8),(5,0),(5,1)] do
    let bad := g.set i {g[i]! with proofs := g[i]!.proofs.set j [.con .zero]}
    raw r s!"damaged first_diff {i}.{j}" bad false
  let high := 2^32-1
  let words := [[],[0],[1],[1,2],[1,3],[high],[high,high],[high,0,high],
    [0,1,2,3],List.range 128,List.range 127 ++ [high]]
  for a in words do
    for b in words do
      let n := common a b
      let xs := input a b
      require "first_diff: exact visit count and machine observation"
        (Views.outcome l.image xs 8192 == some (.normal n) &&
          Views.familyResult l xs n == .fault && Views.familyResult l xs (n+1) == .returned n)
  IO.println "Checked both first_diff views, common-prefix results, visit counts and one-sided refutation"

end Checks.Difference
