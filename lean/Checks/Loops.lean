import Checks.Scalar

/- Exercise cut selection separately from the counted ownership walk,
   then check both together on packed v31 frames. -/
namespace Checks
open Oath Oath.BIR

private def cuts : IO Unit := do
  let pre := [Instr.jump 1]
  let head := [Instr.branch 0 2 3]
  let back := [Instr.jump 1]
  let stop := [Instr.ret 0]
  let cfg := [pre,head,back,stop]
  let check := fun bs => CFG.validate bs [] 0 [(2,1)]
  require "empty carried state" (check cfg == some (some ⟨0,1,2,[],[]⟩) &&
    Loop.stateTy [] == N && Loop.tuple (fun _ => Y) [] == Z)
  require "multiple latches" (CFG.validate (cfg ++ [back]) [] 0 [(2,1),(4,1)]).isNone
  require "self-loop" (CFG.validate [pre,[.jump 1]] [] 0 [(1,1)]).isNone
  require "entry header" (CFG.validate [[.jump 1],[.jump 0]] [] 0 [(1,0)]).isNone
  require "branch into header" (check [[.branch 0 1 3],head,back,stop]).isNone
  require "branch out of latch" (check [pre,head,[.branch 0 1 3],stop]).isNone
  require "two preheaders" (check [[.branch 0 4 5],head,back,stop,pre,pre]).isNone
  require "side entry past header" (check [[.branch 0 4 2],head,back,stop,pre]).isNone
  require "cycle after cutting latch" (check [pre,head,back,[.branch 0 3 4],stop]).isNone
  require "no normal exit" (check [pre,head,back,[.trap .overflow none]]).isNone
  -- The only use of 2 is after the loop. 3 is overwritten before
  -- being read. The store to argument 0 prevents it from being captured.
  let load := fun i => Instr.copy (.reg i) (.slot i) false
  let store := fun i => Instr.copy (.slot i) (.reg i) false
  let mixed := [pre,[load 1,load 0,.branch 1 2 3],[store 0,.jump 1],
    [store 3,load 3,load 2,.ret 2]]
  require "typed live-in order and exit use"
    (CFG.validate mixed [.u8,.bool,.u8,.u8] 1 [(2,1)] ==
      some (some ⟨0,1,2,[],[(0,false),(1,true),(2,false)]⟩))
  -- Both forward edges agree. The back-edge alone empties slot 0.
  let os := List.replicate 4 (Wire.Ownership.mk [some true] [])
  let walk := fun take => Wire.walk [pre,[load 0,.branch 0 2 3],
    [.copy (.reg 1) (.slot 0) take,.jump 1],stop] os 256 [⟨0,[],[.slot 0]⟩] [] []
  require "back-edge ownership" (walk false == some [(2,1)] && (walk true).isNone)

private def nested : IO Unit := do
  let pre := [Instr.jump 1]
  let header := [Instr.branch 0 2 6]
  let inner := [Instr.branch 1 4 5]
  let last := [Instr.branch 2 8 9]
  let bs := [pre,header,[.jump 3],inner,[.jump 3],[.jump 1],[.jump 7],last,[.jump 7],
    [.copy (.reg 3) (.slot 1) false,.ret 3]]
  let cuts := [(4,3),(5,1),(8,7)]
  let plans := fun b => CFG.plans b [.i64,.i64] 1 cuts
  let some ps := plans bs | throw (IO.userError "nested and sequential headers")
  require "inner forwards exit-only slot across outer latch"
    (ps.map Plan.header == [3,1,7] && ps.all fun p => p.fields == [(1,false)])
  require "inner side entry" (plans (bs.set 1 [.branch 0 2 4])).isNone
  require "inner branch latch" (plans (bs.set 4 [.branch 1 3 5])).isNone
  require "missing inner cut" (CFG.plans bs [] 0 cuts.tail).isNone
  for inferred in [false,true] do
    let ops := [Instr.const 0 .i64 17,.copy (.reg 1) (.slot 0) false,
      .binary 2 .i64 .rem inferred 0 1 (some 6),.ret 2]
    let p : Program := ⟨[],[.i64],.i64,[ops],[],[],none⟩
    let some t := reconstruct p .frozen | throw (IO.userError "variable remainder")
    let run := fun n => runSteps p .frozen 0 4 (start p (inputs n 0))
    require "zero remainder guard" (t.eval (inputs 0 0) == .fault &&
      run 0 == some (if inferred then .proofGap (some 6) else .trap .divisionByZero (some 6)))
    for d in [1,2,5,17,18,2^63-1] do
      require "nonzero remainder" (run d == some (.normal (17%d)) &&
        t.eval (inputs d 0) == .returned (17%d))

private def transfers : IO Unit := do
  let fields : Fields := [(0,false),(1,true),(2,false)]
  let plan := Plan.mk 0 1 2 [] fields
  let enter : List Instr := [.const 0 .u8 3,.const 1 .bool 1,.const 2 .u8 7,
    .copy (.slot 0) (.reg 0) false,.copy (.slot 1) (.reg 1) false,
    .copy (.slot 2) (.reg 2) false,.jump 1]
  let header : List Instr := [.copy (.reg 3) (.slot 1) false,.branch 3 2 3]
  let swap : List Instr := [.copy (.reg 4) (.slot 0) true,.copy (.reg 5) (.slot 2) true,
    .const 6 .bool 0,.copy (.slot 0) (.reg 5) false,.copy (.slot 1) (.reg 6) false,
    .copy (.slot 2) (.reg 4) false,.jump 1]
  let p : Program := ⟨[],[.u8],.u8,[enter,header,swap,[.copy (.reg 7) (.slot 2) false,.ret 7]],[plan],[],none⟩
  let some b := Loop.recover p .contract | throw (IO.userError "swap reconstruction")
  let x := inputs 0 0
  require "simultaneous mixed transfer" (b.fields == fields && b.run x 0 == .fault &&
    b.run x 1 == .fault && b.run x 2 == .returned 3 &&
    runSteps p .contract 0 32 (start p x) == some (.normal 3))
  for bad in [{plan with preheader := 1}, {plan with latch := 0}, {plan with captures := [0]},
              {plan with fields := [(0,false),(1,false),(2,false)]},
              {plan with fields := fields.dropLast}] do
    require "mismatched transfer" (Loop.recover {p with plans := [bad]} .contract).isNone
  let change := fun i ops => Loop.recover {p with blocks := p.blocks.set i ops} .contract
  require "uninitialized on entry" (change 0 (enter.eraseIdx 5)).isNone
  require "taken and not restored" (change 2 (swap.eraseIdx 5)).isNone
  require "register carried across header" (change 1 [.branch 1 2 3]).isNone
  require "both arms visited" (change 1 [.const 3 .bool 0,.branch 3 9 3]).isNone

private def countdown (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "countdown" 11
  let f ← frameStart bytes 23
  let p ← machine bytes
  let (m,_) ← contract dir "countdown"
  require "countdown cut" (p.loop == some ⟨1,2,4,[],[(1,false)]⟩ &&
    countdownContract.validate bytes m && (reconstruct p .contract).isNone)
  let some b := Loop.recover p .contract | throw (IO.userError "countdown reconstruction")
  for i in [:256] do
    let x := inputs i 0
    let o := if i == 0 then Outcome.denied else .normal 0
    require "countdown admission, exclusion and exact visit bound"
      (runSteps p .contract 0 (32 + 16*i) (start p x) == some o &&
       b.run x (i+1) == o.observe && b.run x i == (if i == 0 then .denied else .fault))
  require "frozen requires traps before entry"
    (runSteps p .frozen 0 16 (start p (inputs 0 0)) == some (.trap .requiresClause (some 0)))
  for c in [{countdownContract with unary := false}, {countdownContract with witness := (1,1)},
            {countdownContract with witness := (0,0)}, {countdownContract with domain := .lit true},
            {countdownContract with post := .predicate (.lit true)}] do
    require "wrong loop contract" (!c.validate bytes m)
  -- A zero decrement is well formed, and prevents positive inputs
  -- from leaving the loop. No number of tested visits suffices.
  let stuck := bytes.set (f+517) 0
  let q ← machine stuck
  require "nonprogressing loop" (!countdownContract.validate stuck m &&
    (runSteps q .contract 0 512 (start q (inputs 1 0))).isNone)

private def repeated (bytes : List Nat) (g : Graph) : IO Unit := do
  let f ← frameStart bytes 17
  let p ← machine bytes
  require "repeated reconstruction" (p.loop == some ⟨0,1,3,[0],[(1,false),(2,false)]⟩ &&
    Computation.recover p .frozen == some (repeatedRun false) && repeatedClaim.validate bytes g)
  malformed bytes f [("preheader bypass",305,3),("branch to header",353,1),
    ("self latch",493,3),("bad latch destination",493,6),("dead exit",354,3),
    ("header ownership",74,5),("uninitialized accumulator",299,1),
    ("ownership after take",163,1),("unreachable register",481,13)]
  -- Register 0 is defined in the preheader and used before the loop.
  -- Reuse it for the constant in the latch and adjust its only use.
  -- All reads are still dominated and well typed.
  let dup := (bytes.set (f+392) 0).set (f+420) 0
  require "SSA uniqueness across blocks" (decode dup).isNone
  for (i,v) in [(292,1),(346,24),(395,2),(447,1),(481,10),(531,1)] do
    let edit := bytes.set (f+i) v
    -- The load on exit also has a CopyPlace ownership annotation.
    let changed := if i == 531 then edit.set (f+525) v else edit
    require s!"well-formed alteration at {i}" (decode changed).isSome
    require "changed initialization, comparison, update or exit"
      (!repeatedClaim.validate changed g)
  let stale ← machine (bytes.set (f+481) 10)
  require "stale accumulator" (runSteps stale .frozen 0 32 (start stale (inputs 1 0)) ==
    some (.normal 0) && Computation.recover stale .frozen == some (repeatedRun true))
  for n in [0,1,2,3,7,63] do
    let x := inputs n 0
    require "repeated visits" (runSteps p .frozen 0 (32+16*n) (start p x) == some (.normal (2*n)) &&
      (repeatedRun false).run x n == .fault && (repeatedRun false).run x (n+1) == .returned (2*n))
  -- Start a visit close to the representation limit to check each
  -- arithmetic origin without running an enormous number of iterations.
  let maxI := 2^63-1
  let visit := fun q i a => runSteps q .frozen 0 20
    (.top ⟨1,0,fun | .slot 0 => some (.word maxI) | .slot 1 => some (.word i)
                   | .slot 2 => some (.word a) | _ => none⟩)
  let inferred ← machine (bytes.set (f+470) 27)
  let plusTwo ← machine (bytes.set (f+395) 2)
  let checked ← machine ((bytes.set (f+395) 2).set (f+418) 0)
  require "accumulator overflow origin" (visit p 0 maxI == some (.trap .overflow (some 18)) &&
    visit inferred 0 maxI == some (.proofGap (some 18)))
  require "counter overflow origin" (visit plusTwo (maxI-1) 0 == some (.proofGap (some 13)) &&
    visit checked (maxI-1) 0 == some (.trap .overflow (some 13)))

def graph (dir : System.FilePath) (name : String) : IO Graph := do
  let (s,p) ← Oath.Frame.graphFiles (dir / s!"{name}.ogs") (dir / s!"{name}.ogp")
  let .ok g := Oath.Frame.decodeGraph s p | throw (IO.userError name)
  return g

private def comparisonTests (r : Runner) (a b : List Nat) (g : Graph) : IO Unit := do
  require "ordered substitution" (comparison.validate a b g && !comparison.validate b a g &&
    !comparison.validate a a g && !comparison.validate b b g)
  for c in [{comparison with leftWitness := 5},{comparison with rightWitness := 3},
            {comparison with leftName := comparison.rightName}, {comparison with rightName := []},
            {comparison with domain := .lam N Y},{comparison with function := .lam N Z}] do
    require "wrong substitution consumer" (!c.validate a b g)
  let root := g[7]!
  for deps in [[1,2,6,5],[1,2,5],[1,2,5,5],[1,2,4,6],[1,5,6]] do
    require "misdirected equality dependencies"
      (!comparison.validate a b (g.set 7 {root with deps}))
  let invalid := g.set 7 {root with proofs := [[.con .zero]]}
  require "equality proof independently required"
    (comparison.validate a b invalid && !checkGraph 2000000 invalid)
  -- Keep the exact labels and dependencies; offer a checked but
  -- unrelated result at each role, including each admission.
  for (i,j) in [(5,1),(6,1),(7,0)] do
    let seg := g[i]!
    let some d := seg.spec[j]? | throw (IO.userError "missing substitution role")
    let spec := seg.spec.set j {d with statement := [.con .nat]}
    let other := g.set i {seg with spec, proofs := seg.proofs.set j [.con .zero]}
    raw r s!"unrelated substitution role {i}.{j}" other true
    require "unrelated theorem" (!comparison.validate a b other)
  -- Beta-expand a closed definition. Raw conversion still succeeds,
  -- so a refusal specifically exercises the relocated body pins.
  for (i,j) in [(0,127),(0,78),(2,1),(2,14),(1,0),(1,1)] do
    let seg := g[i]!
    let some d := seg.spec[j]? | throw (IO.userError "missing pinned declaration")
    let some body := d.definition | throw (IO.userError d.name)
    let n := body.length
    let expanded := body ++ [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]
    let other := g.set i {seg with spec := seg.spec.set j {d with definition := some expanded}}
    raw r s!"beta-expanded {d.name}" other true
    require s!"pin {d.name}" (!comparison.validate a b other)

def loopTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  cuts
  nested
  transfers
  countdown dir
  let a ← envelope dir "repeated" 6
  let b := (← Oath.Frame.readFile (dir / "double.bir") 65536).data.toList.map UInt8.toNat
  let g ← graph dir "repeated"
  repeated a g
  comparisonTests r a b (← graph dir "equiv")
  require "repeated: kernel fixture matches release" (a == (← faultBytes "repeated"))
  for (label,bytes,c,real,bad,n,k,wrong,actual) in
      [("mul",squareBytes b,squareClaim,squareRun true,squareRun false,2^32,0,2^64,Outcome.trap .overflow (some 0)),
       ("back",a,zeroClaim,repeatedRun false,repeatedRun true,1,2,0,.normal 2)] do
    let altered ← faultGraph g label
    raw r s!"translator: {label}" altered true
    frozenDisagreement label bytes c altered real bad n k wrong actual
  IO.println "Checked loop cuts, transfers, 256 countdown inputs, substitution, multiplication and back-edge faults"

end Checks
