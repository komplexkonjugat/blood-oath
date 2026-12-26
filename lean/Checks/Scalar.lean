import Checks.Claims
import Checks.Graph
import Checks.Translator

/- Exercise the decoder, transition function and independent statement
   comparison on the same release artifacts used by ScalarReplay. -/
namespace Checks
open Oath Oath.BIR

private def run (p : Program) (x y : Nat) (m := Mode.contract) (depth := 0) :=
  runSteps p m depth 128 (start p (inputs x y))

def machine (bytes : List Nat) : IO Program := do
  let some p := decode bytes | throw (IO.userError "expected a valid BIR envelope")
  return p

def envelope (dir : System.FilePath) (name : String) (blocks : Nat) : IO (List Nat) := do
  let raw ← Oath.Frame.readFile (dir / s!"{name}.bir") 65536
  let bytes := raw.data.toList.map UInt8.toNat
  let p ← machine bytes
  require name (p.blocks.length == blocks)
  for i in [:bytes.length] do
    require s!"{name}: prefix {i}" (decode (bytes.take i)).isNone
  let padded := bytes.take 5 ++ [128+bytes[5]!,0] ++ bytes.drop 6
  for bad in [bytes.set 0 0, bytes.set 3 2, bytes.set 4 30, bytes.set 4 32,
              bytes.set 6 256, padded, bytes ++ [0], List.replicate 65537 0] do
    require s!"{name}: malformed v31 framing" (decode bad).isNone
  return bytes

-- Locate the packed frame after the variable-length target and reference
-- hashes. Mutation offsets below are local to the pinned v31 test functions.
def frameStart (bytes : List Nat) (regs : Nat) : IO Nat := do
  let indices := bytes.zipIdx.filterMap fun (b,i) =>
    if b == 178 && (bytes.drop (i+1)).take 2 == [1,regs] then some i else none
  let [i] := indices | throw (IO.userError "expected a single packed function")
  return i

def malformed (bytes : List Nat) (start : Nat)
    (edits : List (String × Nat × Nat)) : IO Unit := do
  for (label,i,v) in edits do
    require label (decode (bytes.set (start+i) v)).isNone

private def transferTests (bytes : List Nat) (f : Nat) : IO Unit := do
  let slice := fun a b => (bytes.drop (f+a)).take (b-a)
  let replace := fun (frame : List Nat) =>
    bytes.take (f-2) ++ (uint ByteArray.empty frame.length).data.toList.map UInt8.toNat ++
      frame ++ bytes.drop (f+151)
  -- Add a second parameter and ordinary slot. The same well-formed
  -- function fits the 64-input-bit profile with u32, but not with i64.
  let name := "local1".toList.map Char.toNat
  let two := replace (slice 0 9 ++ [2,0,0,0,0,1,0,1,5] ++ slice 16 36 ++ [2] ++ slice 37 47 ++
    [6] ++ name ++ [1,1,0,1,2] ++ slice 49 63 ++ [1,6] ++ name ++ [1,2,1,1,0,0] ++
    slice 63 128 ++ [2,0,0] ++ slice 130 151)
  let small ← machine (two.set (f-13) 2)
  require "64 input bits" (small.params == [.u32,.u32] && run small 5 7 == some (.normal 10))
  require "over 64 input bits" (decode two).isNone
  -- Replace the second load by a register copy. Only a matching plain
  -- CopyReg annotation makes this a solved v31 instruction.
  let copy := fun (ann : List Nat) =>
    replace (slice 0 87 ++ ann ++ [1,2,3,1,0,0,0] ++ slice 101 151)
  let p ← machine (copy [1,3,1,0,0])
  require "inspect register copy" (run p 5 0 .frozen == some (.normal 10))
  for bad in [[0],[1,3,1,1,0],[1,3,1,0,1],[1,3,2,0,0],[1,2,1,0,0,0]] do
    require "missing or mismatched CopyReg" (decode (copy bad)).isNone
  -- Load, overwrite the parameter slot, take it, then read the register
  -- or try to read the emptied slot. Update ownership and effect counts.
  let change := fun (last : List Nat) => replace (
    slice 0 16 ++ [4] ++ slice 17 21 ++ [0,0,0,1,0,1, 0,0,0,1,0,0] ++ slice 25 72 ++
    [4] ++ slice 73 87 ++ [0,1,2,35,0,0,0,0,0, 1,1,1,0,0,0,1,2,37,1,0,0,0] ++
    last ++ slice 112 139 ++ [4,0,0] ++ slice 140 151)
  let ok ← machine (change [1,3,2,0,1,1,0,3,2,1,0,0])
  require "overwrite and take" (run ok 5 0 .frozen == some (.normal 5))
  require "overwrite does not survive take"
    (decode (change [1,2,2,0,0,0,1,0,34,2,0,0,0,0])).isNone

def branchFaultMatches (bytes : List Nat) (m : Oath.Module) : Bool := Id.run do
  let some p := decode bytes | return false
  let some first := p.blocks.head? | return false
  let some (.branch i a b) := first.getLast? | return false
  let block := first.dropLast ++ [.branch i b a]
  let q := {p with blocks := p.blocks.set 0 block}
  let some bad := Computation.recover q .contract | return false
  return a != b && midpointContract.inScope && decide (midpointContract.shape p) &&
    matchesRoots m (midpointContract.entry bad) (midpointContract.live bad) &&
    bad.run (inputs 0 1) 0 == .returned 0

def frozenDisagreement (label : String) (bytes : List Nat) (c : Frozen) (g : Graph)
    (real bad : Computation) (n k wrong : Nat) (actual : Outcome) : IO Unit := do
  let p ← machine bytes
  let x := inputs n 0
  require s!"{label}: graph matches the injected fault" (faultMatches bytes c g real bad)
  require s!"{label}: independent validation" (!c.validate bytes g)
  require s!"{label}: machine and faulty computation disagree"
    (runSteps p .frozen 0 64 (start p x) == some actual &&
      (real.check Frozen.representation).run x k == actual.observe &&
      (bad.check Frozen.representation).run x k == .returned wrong && actual.observe != .returned wrong)

private def doubleTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "double" 1
  require "double: kernel fixture matches release" (bytes == (← faultBytes "double"))
  let f ← frameStart bytes 3
  transferTests bytes f
  malformed bytes f [
    ("packed tag",0,177), ("missing counted ownership",1,0), ("RC flag",3,1),
    ("bad RLE length",15,5), ("uninitialized argument",15,0), ("function def",29,1),
    ("parameter slot",44,1), ("parameter type",45,2), ("return type",47,0),
    ("slot index",49,1), ("register type",64,2), ("block id",68,1),
    ("ownership tag",74,1), ("ownership destination",75,2), ("slot index in load",83,1),
    ("origin option",102,2), ("unsupported instruction",104,255), ("duplicate def",105,1),
    ("destination out of range",105,3), ("wrong operand type",106,0),
    ("wrapping",107,5), ("unsupported binary instruction",107,255),
    ("undefined register",108,2), ("operand out of range",109,3),
    ("unknown terminator",112,255), ("return register",113,3),
    ("wrong return effect",148,1), ("wrong edge count",149,2), ("bad name index",153,1)]
  require "short frame" (decode (bytes.set (f-2) 150)).isNone
  let longer := (bytes.take (f+151) ++ [0] ++ bytes.drop (f+151)).set (f-2) 152
  require "trailing byte inside packed frame" (decode longer).isNone
  require "unsupported scalar type" (decode (bytes.set (f-13) 6)).isNone
  let p ← machine bytes
  require "invalid pc gets stuck"
    (runSteps p .frozen 0 1 ((start p (inputs 0 0)).goto 1) == some .stuck)
  let inferred := bytes.set (f+107) 27
  let q ← machine inferred
  let sub ← machine (bytes.set (f+107) 1)
  require "signed difference" (run sub (2^63-1) 0 .frozen == some (.normal 0) &&
    (reconstruct sub .frozen).isSome)
  for n in [0,5,1000000,2^62-1] do
    require "signed addition" (run p n 0 .frozen == some (.normal (n+n)))
  require "checked overflow" (run p (2^62) 0 .frozen == some (.trap .overflow (some 0)))
  require "violated inferred fact" (run q (2^62) 0 .frozen == some (.proofGap (some 0)))
  require "both opcodes require the guard" (reconstruct p .frozen == reconstruct q .frozen)
  let square ← machine (bytes.set (f+107) 2)
  let inferredSquare ← machine (bytes.set (f+107) 29)
  for n in [0,1,5,3037000499] do
    require "signed product" (run square n 0 .frozen == some (.normal (n*n)) &&
      run inferredSquare n 0 .frozen == some (.normal (n*n)))
  for n in [3037000500,2^32] do
    require "checked product overflow vs violated NoWrap"
      (run square n 0 .frozen == some (.trap .overflow (some 0)) &&
       run inferredSquare n 0 .frozen == some (.proofGap (some 0)))
  require "both product opcodes require the same guard"
    ((reconstruct square .frozen).isSome &&
      reconstruct square .frozen == reconstruct inferredSquare .frozen)
  for code in [3,4,30,31] do
    let byInput ← machine (bytes.set (f+107) code)
    let div := code == 3 || code == 30
    require "only remainder admits a register divisor" ((reconstruct byInput .frozen).isNone == div &&
      run byInput 5 0 .frozen == some (.normal (if div then 1 else 0)) &&
      run byInput 0 0 .frozen == some (if code < 27 then .trap .divisionByZero (some 0)
        else .proofGap (some 0)))
    if !div then
      let a := Expr.input 0
      require "both remainder modes guard the real divisor" (reconstruct byInput .frozen ==
        some (.guard (.lt (.lit 0) a) (.returned (.rem a a))))
  let (s,e) ← Oath.Frame.graphFiles (dir / "double.ogs") (dir / "double.ogp")
  let .ok g := Oath.Frame.decodeGraph s e | throw (IO.userError "double graph")
  require "frozen validation" (doubleClaim.validate bytes g && doubleClaim.validate inferred g)
  for c in [{doubleClaim with witness := 6}, {doubleClaim with witness := 2^63},
            {doubleClaim with name := []},
            {doubleClaim with domain := Term.lam N Y}, {doubleClaim with function := Term.lam N Z}] do
    require "wrong frozen consumer selection" (!c.validate bytes g)
  let faulty := guardFault g (← guardFaultTables)
  let pair := encodeGraph faulty
  let .ok parsed := Oath.Frame.decodeGraph pair.1 pair.2 | throw (IO.userError "fault graph")
  require "fault injection: changed graph, valid identities"
    (parsed == faulty && pair.1 != s && pair.2 != e && checkGraph Graph.maxFuel parsed)
  r.cli "translator omitted the sum guard" true pair false "" true
  frozenDisagreement "guard" bytes doubleClaim parsed (doubleRun true) (doubleRun false)
    (2^62) 0 (2^63) (.trap .overflow (some 0))
  let bad := Tree.returned (.add (.input 0) (.input 0))
  require "omitted guard: independently rejected after successful raw replay"
    (matchesRoots (Graph.statements parsed) (Frozen.entry (.scalar bad)) (doubleClaim.live (.scalar bad)) &&
      !doubleClaim.validate bytes parsed && !doubleClaim.validate inferred parsed)

def contract (dir : System.FilePath) (name : String) : IO (Oath.Module × List Terms) := do
  let s ← Oath.Frame.readFile (dir / s!"{name}.ocs")
  let p ← Oath.Frame.readFile (dir / s!"{name}.ocp")
  let .ok data := Oath.Frame.decode s p | throw (IO.userError name)
  return data

private def remainingTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "remaining" 6
  let f ← frameStart bytes 27
  malformed bytes f [
    ("signed extension",354,0), ("unsupported literal",401,65), ("non-Boolean branch",416,4),
    ("cycle",417,0), ("invalid false successor",418,6), ("unreachable block",418,1),
    ("jump out of bounds",507,6), ("wrong block index",509,3),
    ("mismatched TakeSlot",524,2), ("unsupported trap",701,255)]
  let p ← machine bytes
  let mut count := 0
  for x in [:256] do
    for y in [:256] do
      let actual := run p x y
      if x+y ≤ 60 then
        require "remaining return" (actual == some (.normal (60-x-y)))
        count := count + 1
      else require "remaining denial" (actual == some .denied)
  require "remaining admission count" (count == 1891)
  for (mode,depth) in [(Mode.frozen,0),(.contract,1)] do
    require "requires outside contract entry" (run p 61 0 mode depth == some (.trap .requiresClause (some 0)))
  -- Change only the widened addition in the requirement to subtraction.
  let checked ← machine (bytes.set (f+389) 1)
  let inferred ← machine (bytes.set (f+389) 28)
  require "arithmetic in requires traps" (run checked 0 1 == some (.trap .overflow (some 1)))
  require "false inference in requires" (run inferred 0 1 == some (.proofGap (some 1)))
  let (m,ps) ← contract dir "remaining"
  require "remaining validation" (remainingContract.validate bytes m)
  require "unbound contract index"
    (!({remainingContract with domain := .lt (.input 1) (.input 2)}).inScope &&
     !({remainingContract with post := .predicate (.eq (.input 0) (.input 3))}).inScope)
  for c in [{remainingContract with witness := (1,0)}, {remainingContract with witness := (256,0)},
            {remainingContract with word := .u16}, {remainingContract with defined := none},
            {remainingContract with post := .predicate (.lit true)},
            {remainingContract with domain := .lit false}] do
    require "wrong contract selection" (!c.validate bytes m)
  for (i,v) in [(401,64),(444,59),(701,5),(410,23)] do
    let changed := bytes.set (f+i) v
    let _ ← machine changed
    require "wrong constant, trap or comparison" (!remainingContract.validate changed m)
  let some d := m[99]? | throw (IO.userError "missing guard")
  let some body := d.definition | throw (IO.userError "opaque guard")
  -- A beta expansion leaves the proofs valid, including all users of
  -- this binding. The validator nevertheless needs the exact pinned body.
  let n := body.length
  let expanded := body ++ [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]
  let altered := m.set 99 {d with definition := some expanded}
  r.raw "definitionally equal guard" true altered ps
  require "changed transparent guard" (!remainingContract.validate bytes altered)
  -- Keep the real labels and a raw derivation; replace only admission
  -- with an unrelated theorem. The raw module still checks.
  let some live := m.getLast? | throw (IO.userError "missing admission")
  let other := m.dropLast ++ [{live with statement := [.con .nat]}]
  r.raw "unrelated admission" true other (ps.dropLast ++ [[.con .zero]])
  require "unrelated admission rejected" (!remainingContract.validate bytes other)

private def midpointTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "midpoint_u32" 14
  require "midpoint_u32: kernel fixture matches release" (bytes == (← faultBytes "midpoint_u32"))
  let f ← frameStart bytes 36
  malformed bytes f [
    ("unreachable at short-circuit join",689,4), ("cycle on second arm",808,7),
    ("infeasible edge",831,14), ("non-dominating branch register",829,17),
    ("infeasible join read",829,18), ("truncation",872,2)]
  let p ← machine bytes
  let hi := 2^32-1
  for (a,b) in [(0,1),(0,hi),(1,hi),(hi-1,hi),(hi,hi),(hi,0),(0,0)] do
    let expected := if a < b then Outcome.normal ((a+b)/2) else .denied
    require "u32 midpoint" (run p a b == some expected)
  let third ← machine (bytes.set (f+569) 3)
  require "positive constant divisor" ((reconstruct third .contract).isSome &&
    run third 0 8 == some (.trap .ensuresClause (some 10)))
  let zero ← machine (bytes.set (f+569) 0)
  let checked ← machine ((bytes.set (f+569) 0).set (f+578) 3)
  require "inferred divisor" (run zero 0 1 == some (.proofGap (some 22)))
  require "checked divisor" (run checked 0 1 == some (.trap .divisionByZero (some 22)))
  let (m,ps) ← contract dir "midpoint_u32"
  require "changed divisor needs a new proof" (!midpointContract.validate (bytes.set (f+569) 3) m)
  require "zero and variable divisors refused" ((reconstruct zero .contract).isNone &&
    (reconstruct checked .contract).isNone && (calculate .u32 (.input 0) (.input 1) .div).isNone)
  require "midpoint validation" (midpointContract.validate bytes m && checkModule 2000000 m ps)
  let q ← machine (flipBranch bytes)
  require "reversed branch denies witness" (run q 0 1 == some .denied)
  require "reversed branch exposes inferred underflow" (run q 1 0 == some (.proofGap (some 23)))
  require "reversed branch: only the incorrect computation matches"
    (branchFaultMatches (flipBranch bytes) m && !branchFaultMatches bytes m &&
      !midpointContract.validate (flipBranch bytes) m)
  -- The native test generates the exact new subject labels. Also reframe
  -- with unrelated labels here: neither semantic verdict can depend on them.
  let relabeled := m.zipIdx.map fun (d,i) => {d with name := s!"d{i}"}
  r.raw "midpoint with fresh labels" true relabeled ps
  require "branch comparison independent of labels"
    (midpointContract.validate bytes relabeled && !midpointContract.validate (flipBranch bytes) relabeled)

def scalarTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  doubleTests r dir
  remainingTests r dir
  midpointTests r dir
  IO.println "Checked three v31 envelopes, 65536 remaining inputs, malformed frames, guard and branch faults"

end Checks
