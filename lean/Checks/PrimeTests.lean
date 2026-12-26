import Checks.Loops
import Checks.Counter
import Checks.PrimeSpec

/- Check the released graphs against their own domains. In particular
   the two identical functions in the specification blocks do not give
   the million-byte program the trial solver's larger domain. -/
namespace Checks.Primes
open Oath Oath.BIR

private def million := "78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b"
private def full := "50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430"

private inductive Solver where
  | trial | sieve | packed
  deriving DecidableEq

private def positive (dir : System.FilePath) (name target : String) (solver : Solver) :
    IO (List Nat × Graph) := do
  let g ← graph dir name
  let bytes ← envelope dir name (match solver with | .trial => 17 | .sieve => 26 | .packed => 21)
  let some (p,t) := linkRun .frozen bytes | throw (IO.userError s!"{name}: reconstruction")
  let (limit,wrong) := if solver == .sieve then (1000000,10000000) else (10000000,1000000)
  let c := claim target limit
  require s!"{name}: checked graph, totality and admission"
    (checkGraph Graph.maxFuel g && c.validate bytes g && !(claim target wrong).validate bytes g &&
     !({c with witness := 5} : Frozen).validate bytes g &&
     !({c with function := .lam N Z} : Frozen).validate bytes g)
  require s!"{name}: input capture" (p.plans.all fun plan => plan.captures == [0])
  match solver with
  | .trial => require name (p.plans.map Plan.header == [1,5])
  | .sieve => require name (p.plans.map Plan.header == [15,1,8] &&
      p.plans.all fun plan => plan.fields.head? == some (1,.bytes 1000001))
  | .packed =>
    let fields : Fields := [(1,.bytes 625000),(2,.num),(3,.num)]
    require s!"{name}: nested loop state" (p.plans ==
      [⟨19,5,17,[0],fields⟩,⟨10,12,14,[0],fields ++ [(4,.num)]⟩])
    let ops := (p.blocks[14]!.drop 15).take 5
    require s!"{name}: separate read and write indices" (ops == [
      .trunc 56 55 .u64 .u8, .binary 57 .u8 .shl true 49 56 (some 71),
      .memory (.load 58 1 48 .checked (some 65)), .binary 59 .u8 .bitOr false 58 57 (some 64),
      .memory (.store 1 44 59 .proved (some 57))])
  for (n,value) in [(0,0),(1,0),(2,1),(3,2),(4,2),(6,3),(9,4),(15,6),(16,6),(17,7),
                    (25,9),(31,11),(32,11),(33,11),(49,15),(100,25)] do
    let xs := inputs n 0
    require s!"{name}: π({n}) = {value}" (count n == value &&
      runSteps p .frozen 0 10000 (start p xs) == some (.normal value))
    -- Re-evaluating the symbolic read-modify-write closures duplicates
    -- earlier reads. Use the machine for the larger packed observation.
    if solver != .packed || n ≤ 49 then
      let exhausted := if solver == .packed && n < 2 then Result.returned 0 else .fault
      require s!"{name}: visits at {n}" (t.run xs (n+2) == .returned value && t.run xs 0 == exhausted)
  return (bytes,g)

private def point (r : Runner) (dir : System.FilePath) (name pin : String) (spec : Frozen)
    (x expected observed cost : Nat) : IO (List Nat × Graph) := do
  let (bytes,g) ← Counter.checkScalar r dir name pin spec x (.mismatch expected observed) 512
  let frames := encodeGraph g
  let s := r.dir / s!"{name}.ogs"
  let p := r.dir / s!"{name}.ogp"
  IO.FS.writeBinFile s frames.1
  IO.FS.writeBinFile p frames.2
  graphFuel r name g cost s p
  return (bytes,g)

def check (r : Runner) (dir : System.FilePath) (trial sieve stride packed mask : String × String)
    (pairName : String) : IO Unit := do
  let (a,ga) ← positive dir trial.1 trial.2 .trial
  let (b,gb) ← positive dir sieve.1 sieve.2 .sieve
  let (u,gu) ← positive dir packed.1 packed.2 .packed
  let c := claim stride.2 1000000
  let bad := Failure.mismatch 3 4
  let (d,gd) ← point r dir stride.1 million c 6 3 4 417306
  -- Match the name and domain of the substituted subject, so the
  -- changed computation itself must account for the refusal.
  require "prime-count: changed program, stride, observation or domain"
    (!(claim trial.2 1000000).validate a gb && !(claim sieve.2 10000000).validate b ga &&
     !c.validate d gb && !(claim sieve.2 1000000).validateCounter 6 bad b gd 512 &&
     !(claim stride.2 10000000).validateCounter 6 bad d gd 512 &&
     !c.validateCounter 6 (.mismatch 2 4) d gd 512)
  let m := claim mask.2 10000000
  let wrong := Failure.mismatch 4 5
  let (v,gv) ← point r dir mask.1 full m 9 4 5 537609
  let some (_,t) := linkRun .frozen v | throw (IO.userError "mask reconstruction")
  require "prime-count: mask, expected result and domain" (t.run (inputs 9 0) 11 == .returned 5 &&
    !m.validate v gu && !(claim packed.2 10000000).validateCounter 9 wrong u gv 512 &&
    !(claim mask.2 1000000).validateCounter 9 wrong v gv 512 &&
    !m.validateCounter 9 (.mismatch 3 5) v gv 512)
  let g ← graph dir pairName
  let pair := fullPair trial.2 packed.2
  require "prime-count: full ordered substitution and both admissions" (checkGraph Graph.maxFuel g &&
    pair.validate a u g && !(fullPair packed.2 trial.2).validate u a g &&
    !(fullPair trial.2 sieve.2).validate a b g && !(fullPair trial.2 mask.2).validate a v g &&
    !pair.validate a u ga && !pair.validate a u gu &&
    !({pair with domain := c.domain} : BIR.Equiv).validate a u g &&
    !({pair with leftWitness := 5} : BIR.Equiv).validate a u g &&
    !({pair with rightWitness := 5} : BIR.Equiv).validate a u g)
  IO.println "Checked trial/packed substitution, restricted byte sieve and OCV2 mismatches at 6 and 9"

def tests (r : Runner) (dir : System.FilePath) : IO Unit :=
  check r dir ("trial","demo.trial") ("sieve","demo.sieve") ("stride","demo.stride")
    ("packed","demo.packed") ("mask","demo.mask") "trial-packed"

end Checks.Primes
