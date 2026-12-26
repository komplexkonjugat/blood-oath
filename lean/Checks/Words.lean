import Checks.WordCases
import Checks.Loops
import Checks.Counter

namespace Checks.WordCases
open Oath Oath.BIR

-- Replace the single arithmetic instruction, keeping its site fixed.
private def operation (ty : Ty) (op : Bin) (inf : Bool) : Program :=
  ⟨[],[ty,ty],ty,[[.copy (.reg 0) (.slot 0) false,.copy (.reg 1) (.slot 1) false,
    .binary 2 ty op inf 0 1 (some 6),.ret 2]],[],[],none⟩

private def operations : IO Unit := do
  for ty in [Ty.u8,.u16,.u32,.u64] do
    let w := ty.width
    let top := 2^(w-1)
    let cap := 2^w-1
    let xs := if w == 8 then List.range 256 else [0,1,2,top-1,top,top+1,cap-1,cap]
    let ys := if w == 8 then List.range 256 else [0,1,w-1,w,w+1,top,cap]
    for op in [Bin.bitAnd,.bitOr,.shl,.shr] do
      let shift := op == .shl || op == .shr
      for inf in (if shift then [false,true] else [false]) do
        let p := operation ty op inf
        let some t := reconstruct p .contract | throw (IO.userError "word operation")
        for a in xs do
          for b in ys do
            let args := inputs a b
            let expected := if shift && b ≥ w then
                if inf then Outcome.proofGap (some 6) else .trap .shiftOutOfBounds (some 6)
              else .normal (match op with
                | .bitAnd => a &&& b
                | .bitOr => a ||| b
                | .shl => (a * 2^b) % (cap+1)
                | _ => a / 2^b)
            unless runSteps p .contract 0 4 (start p args) == some expected &&
                t.eval args == expected.observe do
              throw (IO.userError s!"{repr op} {w} {inf} {a} {b}")
  for t in [Ty.u8,.u16,.u32] do
    let p : Program := ⟨[],[.u64],t,[[.copy (.reg 0) (.slot 0) false,
      .trunc 1 0 .u64 t,.ret 1]],[],[],none⟩
    let some r := reconstruct p .contract | throw (IO.userError "truncation")
    let cap := 2^t.width
    for n in [0,1,cap-1,cap,cap+1,2^63,2^64-1] do
      let a := inputs n 0
      require "low bits survive" (r.eval a == .returned (n%cap) &&
        runSteps p .contract 0 3 (start p a) == some (.normal (n%cap)))
  let back : Program := ⟨[],[.u64],.i64,[[.copy (.reg 0) (.slot 0) false,
    .toSigned 1 0 (some 5),.ret 1]],[],[],none⟩
  let some r := reconstruct back .frozen | throw (IO.userError "reverse bitcast")
  for n in [0,1,2^63-1,2^63,2^64-1] do
    let a := inputs n 0
    let o := if n < 2^63 then Outcome.normal n else .outsideProfile (some 5)
    require "high bit excludes the signed profile" (r.eval a == o.observe &&
      runSteps back .frozen 0 3 (start back a) == some o)

private def mutations : IO Unit := do
  let b ← faultBytes "words/clip"
  let f ← frameStart b 6
  malformed b f [("cast kind",115,2),("signed left operand",136,0),("shift width",134,1),
    ("truncation source",145,3),("truncation destination",146,2),("extend in place of truncate",147,1),
    ("bitcast in place of truncate",147,9),("read before definition",148,4),("widen via truncate",158,2)]
  let b ← faultBytes "words/count"
  let f ← frameStart b 5
  for code in [11,14,15,34,255] do
    require "unsupported word opcode" (decode (b.set (f+128) code)).isNone
  require "only the inferred annotation changed" (b.set (f+128) 33 == (← faultBytes "words/inferred"))
  for (code,op,inf) in [(12,Bin.shl,false),(32,.shl,true),(13,.shr,false),(33,.shr,true)] do
    let p ← machine (b.set (f+128) code)
    let some a := reconstruct p .frozen | throw (IO.userError "shift guard")
    for n in [0,1,7,8,9,255,256,263,264,2^63-1] do
      let k := n % 256
      let args := inputs n 0
      let o := if k < 8 then Outcome.normal (if op == .shl then 2^k else 1 / 2^k)
        else if inf then .proofGap (some 1) else .trap .shiftOutOfBounds (some 1)
      require "shift mode and count" (a.eval args == o.observe &&
        runSteps p .frozen 0 6 (start p args) == some o)
  let b ← faultBytes "double"
  let f ← frameStart b 3
  for code in [9,10,12,13,32,33] do
    require "signed operand" (decode (b.set (f+107) code)).isNone

open Oath.Term in
private def flags (r : Runner) (blood : String) : IO Unit := do
  for file in ["flag","flag_rule"] do
    IO.FS.writeFile (r.dir / s!"{file}.proof") (← IO.FS.readFile s!"Checks/words/{file}.proof")
  IO.FS.writeFile (r.dir / "words.proof") (← IO.FS.readFile "../math/words.proof")
  let pin := "cc44a48152cce702d7da3ddc7319bb6f4afea9ae60ab93fce8f6ae363eac6719"
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/words/flag.blood","demo.flag",
    "--frozen","Checks/words/flag.oath","--expect-claim",pin,"--proof",(r.dir / "flag.proof").toString,
    "--budget","0","--emit-bir","--out",(r.dir / "flag.ogp").toString]}
  require s!"flag: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "flag"
  raw r "64-bit folds" g true
  let b := (← Frame.readFile (r.dir / "flag.bir") 65536).data.toList.map UInt8.toNat
  let some (p,t) := linkRun .frozen b | throw (IO.userError "flag reconstruction")
  let odd := glob 37 ⋆ (glob 79 ⋆ ♯0 ⋆ numeral 2) ⋆ numeral 1
  let c : Frozen := ⟨(pointClaim "flag" 3 1).name,squareClaim.domain,
    lam N (glob 11 ⋆ N ⋆ odd ⋆ numeral 1 ⋆ Z),3⟩
  require "64-bit flags: entry and live" (c.validate b g &&
    !({c with function := lam N (numeral 1)} : Frozen).validate b g)
  for n in [0,1,2,3,255,256,2^62,2^63-1] do
    let a := inputs n 0
    require "64-bit flags: neighboring bit" (t.run a 0 == .returned (n%2) &&
      runSteps p .frozen 0 16 (start p a) == some (.normal (n%2)))

private def linked (r : Runner) : IO Unit := do
  let some (_,blood) := r.executables | return
  flags r blood
  let pin := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/words/turn.blood","demo.turn",
    "--frozen","Checks/words/turn.oath","--expect-claim",pin,"--proof","Checks/words/turn.proof",
    "--budget","0","--emit-bir","--out",(r.dir / "turn.ogp").toString]}
  require s!"turn: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "turn"
  raw r "word loop" g true
  let b := (← Frame.readFile (r.dir / "turn.bir") 65536).data.toList.map UInt8.toNat
  let some (p,t) := linkRun .frozen b | throw (IO.userError "word loop reconstruction")
  let c := pointClaim "turn" 1 1
  require "word loop: entry and live" (c.validate b g && !(pointClaim "turn" 1 0).validate b g &&
    !({c with witness := 0} : Frozen).validate b g && !c.validate (← faultBytes "words/count") g)
  for n in [0,1,2,3,7,8,63,255,256,257,2^63-1] do
    let x := inputs n 0
    let o := Outcome.normal (decide (n ≠ 0)).toNat
    require "word loop: execution" (runSteps p .frozen 0 4096 (start p x) == some o &&
      t.run x 64 == o.observe && t.run x 0 == .fault)
  let pin := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"
  let spec := {doubleClaim with name := checked.claim.name, witness := 3}
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/words/count.blood","demo.count",
    "--frozen","Checks/words/count.oath","--expect-claim",pin,"--proof","Checks/words/trap.proof",
    "--counterexample","8:trap","--budget","0","--emit-bir","--out",(r.dir / "shift.ocv").toString]}
  require s!"shift: {out.stdout} {out.stderr}" (out.exitCode == 1 && out.stdout.startsWith "REFUTED")
  let obs := Failure.trap .shiftOutOfBounds (some 1)
  let (bytes,g) ← Counter.checkScalar r r.dir "shift" pin spec 8 obs 4
  require "shift: a proof gap cannot prove a trap" (bytes == (← faultBytes "words/count") &&
    !spec.validateCounter 8 obs (← faultBytes "words/inferred") g 4 &&
    !spec.validateCounter 8 (.trap .overflow (some 1)) bytes g 4)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  operations
  mutations
  let base ← graph dir "repeated"
  for c in all do
    let b ← faultBytes s!"words/{c.wire}"
    require s!"{c.label}: exact typed program" (decode b == some c.program)
    let g ← faultGraph base s!"words/{c.label}"
    raw r s!"translator: {c.label}" g true
    frozenDisagreement c.label b c.claim g c.real c.bad c.x 0 c.wrong c.actual
    require s!"{c.label}: exact step count" (runSteps c.program .frozen 0 (c.steps-1)
      (start c.program (inputs c.x 0))).isNone
  linked r
  IO.println "Checked word widths, all byte pairs, shift modes and eight faulty translations"

end Checks.WordCases
