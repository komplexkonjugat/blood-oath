import Checks.Loops

/- Exercise the full linked v31 envelopes. Offsets are relative to the
   packed function, after variable-length hashes and the frame length. -/
namespace Checks
open Oath Oath.BIR

private def execute (p : Program) (n : Nat) (mode := Mode.frozen) (depth := 0) :=
  runSteps p mode depth 100000 (start p (inputs n 0))

private def recede (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "recede" 10
  let f ← frameStart bytes 22
  let p ← machine bytes
  let (m,_) ← contract dir "recede"
  require "recursive contract" (p.recursive == some 0 && p.callees.isEmpty &&
    recedeContract.validate bytes m && !countdownContract.validate bytes m)
  let some b := Calls.recover p .contract | throw (IO.userError "missing recursive body")
  for i in [:256] do
    let expected := if i == 0 then Outcome.denied else .normal 1
    require s!"recede {i}: entry is outside the recursive depth"
      (execute p i .contract == some expected && b.run (inputs i 0) (i-1) == expected.observe &&
       (i < 2 || b.run (inputs i 0) (i-2) == .fault))
  for (mode,depth) in [(Mode.frozen,0),(.contract,1)] do
    require "requires outside contract entry"
      (execute p 0 mode depth == some (.trap .requiresClause (some 0)))
  -- Supply zero to the first recursive activation by decrementing by
  -- two. This violation cannot discharge the entry by exclusion.
  let bad := bytes.set (f+572) 2
  let q ← machine bad
  let some body := Calls.recover q .contract | throw (IO.userError "missing altered body")
  require "nested precondition" (!recedeContract.validate bad m &&
    execute q 2 .contract == some (.trap .requiresClause (some 0)) &&
    body.run (inputs 2 0) 4 == .fault)
  malformed bytes f [("missing call destination",604,22),("missing target",605,1),
    ("wrong arity",606,0),("by-place",607,1),("uninitialized argument",608,14),
    ("mutable argument",609,1)]

private def siblings (bytes : List Nat) (g : Graph) : IO Unit := do
  let p ← machine bytes
  let f ← frameStart bytes 17
  require "sibling calls" (bisectClaim.validate bytes g && p.recursive == some 1)
  let some b := Calls.recover p .frozen | throw (IO.userError "missing sibling body")
  for (n,k) in [(0,1),(1,1),(2,2),(3,3),(5,4),(8,4),(67,8),(255,9)] do
    require s!"both siblings share the smaller allowance: {n}"
      (execute p n == some (.normal (2*n)) && b.run (inputs n 0) k == .returned (2*n) &&
       b.run (inputs n 0) (k-1) == .fault)
  -- Both addends now read the last returned value.
  let stale := bytes.set (f+477) 14
  let q ← machine stale
  require "distinct sibling results" (execute q 3 == some (.normal 8) &&
    !bisectClaim.validate stale g)
  -- Reversing the signed difference stays within machine range but
  -- leaves the nonnegative profile, even for the inferred opcode.
  for op in [1,28] do
    let edit := ((bytes.set (f+453) op).set (f+454) 12).set (f+455) 11
    let altered ← machine edit
    require "negative difference is outside profile" (!bisectClaim.validate edit g &&
      execute altered 3 == some (.outsideProfile (some 16)))
  -- Change both self calls and their mut row to target the entry. No
  -- direct self edge remains, but there is a two-function cycle.
  let cycle := ((bytes.set (f+412) 0).set (f+463) 0).set (f+492) 0
  require "mutual recursion" (decode cycle).isNone

private def tuples (bytes : List Nat) (g : Graph) : IO Unit := do
  let p ← machine bytes
  let a ← frameStart bytes 4
  let f ← frameStart bytes 23
  require "tuple helper" (p.recursive == some 1 && p.callees.map (·.result) == [.pair,.i64] &&
    splitClaim.validate bytes g)
  let some b := Calls.recover p .frozen | throw (IO.userError "missing pair body")
  for n in [0,1,2,3,5,92,1000000,2^62-1] do
    require s!"pair result and remainder: {n}" (execute p n == some (.normal (2*n)) &&
      b.run (inputs n 0) 64 == .returned (2*n))
  require "checked overflow in helper" (execute p (2^62) == some (.trap .overflow (some 0)) &&
    b.run (inputs (2^62) 0) 64 == .fault)
  malformed bytes a [("wrong call return",146,0),("wrong argument",150,1),
    ("missing projection ownership",163,0),("wrong copy destination",165,3),
    ("wrong ownership field",170,0),("wrong field",179,0),("non-i64 field",180,2)]
  malformed bytes f [("tuple width",420,1),("tuple element",421,2),("tuple type",419,1),
    ("bad recursive target",496,3),("inconsistent projection",528,0),
    ("uninitialized tuple element",665,22),("misordered mut rows",680,2)]
  for edit in [(bytes.set (a+170) 0).set (a+179) 0, (bytes.set (f+519) 0).set (f+528) 0,
               (bytes.set (f+665) 18).set (f+666) 19, bytes.set (f+556) 3] do
    let q ← machine edit
    require "wrong pair or divisor" (execute q 5 != some (.normal 10) &&
      !splitClaim.validate edit g)
  let unguarded := bytes.set (f+556) 0
  for op in [4,31] do
    let q ← machine (unguarded.set (f+579) op)
    let expected := if op == 4 then Outcome.trap .divisionByZero (some 18) else .proofGap (some 18)
    require "zero remainder divisor" (execute q 1 == some expected && (Calls.recover q .frozen).isNone)
  let edited := bytes.set (f+581) 13
  let dynamic ← machine edited
  require "changing the remainder divisor invalidates the existing proof"
    ((Calls.recover dynamic .frozen).isSome && !splitClaim.validate edited g)

private def pins (r : Runner) (a b : List Nat) (g : Graph) : IO Unit := do
  let valid := recursiveComparison.validate a b
  require "recursive substitution" (valid g && !recursiveComparison.validate b a g)
  let root := g[10]!
  for deps in [[1,2,7,9],[1,2,3,9,7],[1,2,3,7,7],[1,2,3,7],[1,3,7,9]] do
    require "ordered recursive dependencies" (!valid (g.set 10 {root with deps}))
  let lib := g[3]!
  for (d,i) in lib.spec.zipIdx do
    if let some body := d.definition then
      let n := body.length
      let other := body ++ [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]
      let changed := g.set 3 {lib with spec := lib.spec.set i {d with definition := some other}}
      raw r s!"beta-expanded recursive {d.name}" changed true
      -- Only the operational definitions are semantic dependencies.
      -- Private totality lemmas remain subject to ordinary raw checking.
      let required := Calls.Pin.all.any fun pin => (pin.entry 0).1 == i
      require s!"recursive pin {d.name}" (valid changed == !required)
  for (i,j) in [(7,1),(9,1),(10,0)] do
    let seg := g[i]!
    let some d := seg.spec[j]? | throw (IO.userError "missing recursive role")
    let spec := seg.spec.set j {d with statement := [.con .nat]}
    let changed := g.set i {seg with spec, proofs := seg.proofs.set j [.con .zero]}
    raw r s!"unrelated recursive role {i}" changed true
    require "wrong recursive conclusion" (!valid changed)

def callTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  recede dir
  let a ← envelope dir "bisect" 1
  let b ← envelope dir "split" 2
  let g ← graph dir "bisect"
  siblings a g
  tuples b (← graph dir "split")
  pins r a b (← graph dir "bisect-split")
  for (label,c,real,bad,n,wrong,actual) in
      [("rise",riseClaim,riseRun true,riseRun false,2^63-1,2^63,Outcome.trap .overflow (some 8)),
       ("field",fieldClaim,fieldRun true,fieldRun false,5,1,.normal 2)] do
    let bytes ← faultBytes label
    let altered ← faultGraph g label
    raw r s!"translator: {label}" altered true
    frozenDisagreement label bytes c altered real bad n 2 wrong actual
  IO.println "Checked nested calls, sibling results, tuple ownership, substitution and two recursive translator faults"

end Checks
