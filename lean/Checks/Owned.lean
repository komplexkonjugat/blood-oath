import Checks.Loops
import Checks.Counter

/- The native tests generate six accepted raw proofs for incorrect
   translations of two linked programs. Here we reconstruct each edit
   independently and compare both roots and the actual observation. -/
namespace Checks.Owned
open Oath Oath.BIR

private inductive Edit where
  | none | rem | store | load | index | stale
  deriving DecidableEq

private def cells (edit : Edit) : Computation :=
  let x := Expr.input 0
  let i := if edit = .index then x else Expr.rem (.lit 3) x
  let j := Expr.rem x (.lit 3)
  let init := ByteExpr.fill (.lit 0)
  let a := if edit = .stale then init else init.put i (.lit 1)
  let check := fun f c p => if edit = f then p else Structured.Path.guard c p
  .structured (.branch (.eq (.lit 2) (.lit 2))
    (check .rem (.lt (.lit 0) x)
      (check .store (.lt i (.lit 2))
        (.guard (.lt (.lit 0) (.lit 3))
          (check .load (.lt j (.lit 2)) (.returned (.get a j)))))) .fault)

private def nest (reset : Bool) : Computation :=
  let outer : Plan := ⟨11,1,9,[0],[(1,.bytes 2),(2,.num)]⟩
  let inner : Plan := ⟨3,5,7,[0],outer.fields ++ [(3,.num)]⟩
  let init := ByteExpr.fill (.lit 0)
  let a := ByteExpr.buffer 1
  let i := Expr.field 2
  let j := Expr.field 3
  let inc := fun (e : Expr) => e.add (.lit 1)
  let resume := Structured.Path.guard (.fits .i64 (inc i))
    (.back outer [(1,.bytes 2 (if reset then init else a)),(2,.num (inc i))])
  let body := Structured.Path.guard (.lt j (.lit 2)) (.guard (.fits .i64 (inc j))
    (.back inner [(1,.bytes 2 (a.put j (.lit 1))),(2,.num i),(3,.num (inc j))]))
  let enter := Structured.Path.enter inner [(1,.bytes 2 a),(2,.num i),(3,.num (.lit 0))]
    (.branch (.lt j (.input 0)) body resume)
  .structured (.branch (.eq (.lit 2) (.lit 2))
    (.enter outer [(1,.bytes 2 init),(2,.num (.lit 0))]
      (.branch (.lt i (.input 0)) enter
        (.guard (.lt (.lit 0) (.lit 2)) (.returned (.get a (.lit 0)))))) .fault)

private def mutations (b : List Nat) : IO Unit := do
  let f ← frameStart b 17
  malformed b f [
    ("initializer element",268,1), ("initializer length",269,3), ("initializer source",270,4),
    ("whole slot destination",277,0), ("bitcast",324,1), ("store root",342,0),
    ("store depth",343,2), ("store projection",344,0), ("store index type",345,5),
    ("store element",346,1), ("store bounds",347,3), ("store source",348,2),
    ("ownership index",412,6), ("ownership mode",414,1), ("load index",422,6),
    ("load element",423,1), ("load mode",424,1)]
  -- Change only the safety mode. Inferred operations must still emit
  -- precisely the same obligation, but failure is a gap, never a trap.
  for (bytes,x,site) in [(b.set (f+312) 31,0,8), (b.set (f+347) 1,4,4),
                          ((b.set (f+414) 1).set (f+424) 1,2,13)] do
    let p ← machine bytes
    require s!"inferred operation {site}" (Computation.recover p .frozen == some (cells .none) &&
      runSteps p .frozen 0 24 (start p (inputs x 0)) == some (.proofGap (some site)))
  let p ← machine b
  let bounds := fun (m : Nat) => {p with blocks := p.blocks.map fun block => block.map fun
    | .memory (.store s i v _ k) => .memory (.store s i v (.indexMax m) k)
    | other => other}
  for (m,x,expected) in [(0,2,Outcome.proofGap (some 4)),(1,4,.proofGap (some 4)),
                           (3,4,.trap .bounds (some 4)),(0,3,.normal 1)] do
    let q := bounds m
    let some t := Computation.recover q .frozen | throw (IO.userError "IndexMax reconstruction")
    let args := inputs x 0
    require "IndexMax precedes bounds" (runSteps q .frozen 0 24 (start q args) == some expected &&
      t.run args 0 == expected.observe)

private def linked (r : Runner) (cellsBIR nestBIR : List Nat) : IO Unit := do
  let some (_,blood) := r.executables | return
  let pin := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/owned/nest.blood","demo.nest",
    "--frozen","Checks/owned/nest.oath","--expect-claim",pin,"--proof","Checks/owned/nest.proof",
    "--budget","0","--emit-bir","--out",(r.dir / "nest.ogp").toString]}
  require s!"nested: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "nest"
  raw r "nested" g true
  let bytes := (← Frame.readFile (r.dir / "nest.bir") 65536).data.toList.map UInt8.toNat
  let c := pointClaim "nest" 1 1
  require "nested: BIR, execution and live run" (bytes == nestBIR && c.validate bytes g &&
    !c.validate cellsBIR g && !(pointClaim "nest" 1 0).validate bytes g &&
    !({c with witness := 0} : Frozen).validate bytes g)
  let pin := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"
  let double := {doubleClaim with name := (pointClaim "cells" 0 0).name, witness := 3}
  for (name,x,text,observed) in [("value",3,"3:6",Failure.mismatch 6 1),
                                 ("trap",2,"2:trap",.trap .bounds (some 13))] do
    let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/owned/cells.blood","demo.cells",
      "--frozen","Checks/owned/cells.oath","--expect-claim",pin,"--counterexample",text,
      "--proof",s!"Checks/owned/{name}.proof","--budget","0","--emit-bir","--out",
      (r.dir / s!"{name}.ocv").toString]}
    require s!"{name}: {out.stdout} {out.stderr}" (out.exitCode == 1 && out.stdout.startsWith "REFUTED")
    let (b,g) ← Counter.checkScalar r r.dir name pin double x observed 24
    require s!"{name}: exact owned program" (b == cellsBIR &&
      !double.validateCounter x observed nestBIR g 64)
    if name == "trap" then
      let f ← frameStart b 17
      let gap := (b.set (f+414) 1).set (f+424) 1
      require "an inferred gap cannot confirm a trap" (!double.validateCounter x observed gap g 24)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let g ← graph dir "repeated"
  let b ← faultBytes "owned/cells"
  mutations b
  for (label,edit,x,wrong,actual) in
      [("rem",Edit.rem,0,1,Outcome.trap .divisionByZero (some 8)),
       ("store",.store,4,0,.trap .bounds (some 4)), ("load",.load,2,0,.trap .bounds (some 13)),
       ("index",.index,1,1,.normal 0), ("stale",.stale,3,0,.normal 1)] do
    let altered ← faultGraph g s!"owned/{label}"
    raw r s!"translator: {label}" altered true
    frozenDisagreement label b (pointClaim "cells" x wrong) altered (cells .none) (cells edit)
      x 0 wrong actual
  let altered ← faultGraph g "owned/nest"
  raw r "translator: nested exit" altered true
  let nestBIR ← faultBytes "owned/nest"
  frozenDisagreement "nested exit" nestBIR (pointClaim "nest" 1 0) altered
    (nest false) (nest true) 1 2 0 (.normal 1)
  linked r b nestBIR
  IO.println "Checked owned byte transfers, guarded remainder, bounds and six faulty translations"

end Checks.Owned
