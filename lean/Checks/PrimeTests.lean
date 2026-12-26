import Checks.Loops
import Checks.Counter
import Checks.PrimeSpec

/- Check the released graphs against their own domains. In particular
   the two identical functions in the specification blocks do not give
   the million-byte program the trial solver's larger domain. -/
namespace Checks.Primes
open Oath Oath.BIR

private def million := "78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b"

private def positive (dir : System.FilePath) (name target : String) (trial : Bool) :
    IO (List Nat × Graph) := do
  let g ← graph dir name
  let bytes ← envelope dir name (if trial then 17 else 26)
  let some (p,t) := linkRun .frozen bytes | throw (IO.userError s!"{name}: reconstruction")
  let (limit,wrong) := if trial then (10000000,1000000) else (1000000,10000000)
  let c := claim target limit
  require s!"{name}: checked graph, totality and admission"
    (checkGraph Graph.maxFuel g && c.validate bytes g && !(claim target wrong).validate bytes g &&
     !({c with witness := 5} : Frozen).validate bytes g &&
     !({c with function := .lam N Z} : Frozen).validate bytes g)
  require s!"{name}: loop headers and array state"
    (p.plans.map Plan.header == (if trial then [1,5] else [15,1,8]) &&
     p.plans.all fun plan => plan.captures == [0] &&
       (trial || plan.fields.head? == some (1,.bytes 1000001)))
  for (n,value) in [(0,0),(1,0),(2,1),(3,2),(4,2),(6,3),(9,4),(16,6),(25,9),(49,15),(100,25)] do
    let xs := inputs n 0
    require s!"{name}: π({n}) = {value}"
      (count n == value && runSteps p .frozen 0 10000 (start p xs) == some (.normal value) &&
       t.run xs (n+2) == .returned value && t.run xs 0 == .fault)
  return (bytes,g)

def check (r : Runner) (dir : System.FilePath) (trial sieve stride : String × String) : IO Unit := do
  let (a,ga) ← positive dir trial.1 trial.2 true
  let (b,gb) ← positive dir sieve.1 sieve.2 false
  let c := claim stride.2 1000000
  let bad := Failure.mismatch 3 4
  let (d,gd) ← Counter.checkScalar r dir stride.1 million c 6 bad 512
  let frames := encodeGraph gd
  let s := r.dir / "stride.ogs"
  let p := r.dir / "stride.ogp"
  IO.FS.writeBinFile s frames.1
  IO.FS.writeBinFile p frames.2
  graphFuel r stride.1 gd 417306 s p
  -- Match the name and domain of the substituted subject, so the
  -- changed computation itself must account for the refusal.
  require "prime-count: changed program, stride, observation or domain"
    (!(claim trial.2 1000000).validate a gb && !(claim sieve.2 10000000).validate b ga &&
     !c.validate d gb && !(claim sieve.2 1000000).validateCounter 6 bad b gd 512 &&
     !(claim stride.2 10000000).validateCounter 6 bad d gd 512 &&
     !c.validateCounter 6 (.mismatch 2 4) d gd 512)
  IO.println "Checked trial division, byte sieve and OCV2 stride mismatch at 6"

def tests (r : Runner) (dir : System.FilePath) : IO Unit :=
  check r dir ("trial","demo.trial") ("sieve","demo.sieve") ("stride","demo.stride")

end Checks.Primes
