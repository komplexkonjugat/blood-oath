import Checks.Views
import Checks.Loops
import Checks.Counter

namespace Checks.Views
open Oath Oath.BIR Oath.BIR.Slice

def image (bytes : List Nat) : IO Image := do
  let some p := Slice.decode bytes | throw (IO.userError "expected well-formed Library BIR")
  return p

def outcome (p : Image) (xs : Inputs) (n := 128) :=
  Slice.observe p (views xs) n (start p.main (scalars xs))

def familyResult (l : Linked) (xs : Inputs) (k := 0) :=
  l.body.run (views xs) l.callee.run (scalars xs) k

def omitted : Body := ⟨[],.returned (.lit 1),.fault⟩

def readFaultMatches (bytes : List Nat) (g : Graph) :=
  let m := Graph.statements g
  let i := g.length-1
  (Slice.linkRun bytes g i).any fun l =>
    l.body == ⟨[],.bind (.read 0 (.lit 0) .checked) omitted.initial,.fault⟩ &&
    Slice.pinned m && claim.pinned m && claim.roots readRequest g m i {l with body := omitted}

def callFaultMatches (bytes good : List Nat) (g : Graph) :=
  let m := Graph.statements g
  let i := g.length-1
  (Slice.linkRun bytes g i).any fun l =>
    (Slice.linkRun good g i).any fun k =>
      l.image.main == k.image.main && l.body == k.body && l.image.leaves != k.image.leaves &&
      l.callee.id == k.callee.id && !l.callee.validate l.image m &&
      Slice.pinned m && claim.pinned m && claim.roots callRequest g m i k

private def wire (bytes : List Nat) (nr : Nat) (edits : List (Int × Nat)) : IO Nat := do
  let f ← frameStart bytes nr
  require "Library is distinct from Report" ((BIR.decode bytes).isNone && (Slice.decode bytes).isSome)
  for i in [:bytes.length] do
    require s!"truncated Library {nr}: {i}" (Slice.decode (bytes.take i)).isNone
  for b in [bytes.set 4 30,bytes.set 4 32,bytes.set 30 1,bytes.set 32 1,bytes ++ [0],
            bytes.take 5 ++ [128+bytes[5]!,0] ++ bytes.drop 6,List.replicate 65537 0] do
    require "malformed immutable envelope" (Slice.decode b).isNone
  for (i,v) in edits do
    require s!"malformed Library {nr}: {i}" (Slice.decode (bytes.set (f+i).toNat v)).isNone
  return f

private def bounds (bytes : List Nat) : IO Unit := do
  let f ← wire bytes 3 [(-16,6),(-4,1),(-2,205),(59,1),(71,2),(110,1),(113,1),(114,0),
    (116,2),(117,3),(118,1),(121,37),(123,1),(125,1),(126,2),(127,3),(128,1),(128,3)]
  -- Edit both Index records (ownership and LoadPlace) and the literal
  -- subscript. A maximum adds a byte to each, including to the frame size.
  let atTwo := bytes.set (f+106) 2
  let bounded := fun (m : Nat) => (atTwo.take (f+118) ++ [2,m] ++
    (atTwo.drop (f+119)).take 9 ++ [2,m] ++ atTwo.drop (f+129)).set (f-2) 206
  let proved := (atTwo.set (f+118) 1).set (f+128) 1
  for (kind,b) in [(Bounds.checked,atTwo),(.proved,proved),(.indexMax 1,bounded 1),(.indexMax 2,bounded 2)] do
    let p ← image b
    let some body := recover p.main none | throw (IO.userError "lost Index")
    require "preserve discarded read"
      (body == ⟨[],.bind (.read 0 (.lit 2) kind) omitted.initial,.fault⟩)
    for words in [[],[4,5],[4,5,6]] do
      let xs := marked words
      let expected := if kind == .indexMax 1 then Outcome.proofGap (some 1)
        else if words.length > 2 then .normal 1
        else if kind == .proved then .proofGap (some 1) else .trap .bounds (some 1)
      require "bounds precedence and simulated reads" (outcome p xs == some expected &&
        familyResult ⟨p,.absent,body⟩ xs == expected.observe)

-- Mixed scalars, arrays and slices: pin both the comparison and its two
-- selected values. The large indices exercise truncation past 2^32.
private def mixed (r : Runner) (lib : Graph) : IO Unit := do
  let bytes ← faultBytes "views/mixed"
  let graph ← viewFixture lib "mixed"
  raw r "mixed arrays and slices" graph true
  let some l := Slice.linkRun bytes graph (graph.length-1)
    | throw (IO.userError "missing heterogeneous entry")
  let point := fun i => [Arg.view (some 2) [8,5],.u64 i,.view none [9,5],.u32 17]
  let request : Request := ⟨"oath_input:probe.pick".toList.map Char.toNat,none,point 1⟩
  let choice := fun c a b => Term.glob 11 ⋆ N ⋆ c ⋆ a ⋆ b
  let read := fun x j => Term.glob 386 ⋆ x ⋆ j
  let bind := fun t => Term.lam lists (Term.lam N (Term.lam lists (Term.lam N t)))
  let ref := choice (below ♯2 (size ♯1))
    (choice (Term.glob 37 ⋆ read ♯3 (numeral 1) ⋆ read ♯1 ♯2) (read ♯3 Z) ♯0)
    (Term.glob 387 ⋆ ♯2)
  let c : Spec := ⟨[.view (some 2),.u64,.view none,.u32],.u32,394,395,394,395,
    [(394,bind Y),(395,bind ref)]⟩
  require "mixed validation" (c.validate request bytes graph)
  for d in [{c with params := [.view (some 3),.u64,.view none,.u32]},
            {c with params := [.view none,.u64,.view none,.u32]},
            {c with definitions := [(394,bind Y),(395,bind Z)]}] do
    require "changed representation or selection" (!d.validate request bytes graph)
  require "wrong static witness length" (!Arg.valid (.view (some 2) [8]) &&
    !c.validate {request with witness := (point 1).set 0 (.view (some 2) [8])} bytes graph)
  for (i,n) in [(0,17),(1,8),(2,2),(2^32,0),(2^32+1,1),(2^64-1,2^32-1)] do
    require "mixed observation" (outcome l.image (point i) == some (.normal n) &&
      familyResult l (point i) == .returned n)

private def pin := "cb0e2f4bf52b8961c9cdfea850780ad2e17d4ff668848bd2d3e1bfc62f677523"

-- Use two real links: the second leaf checks two extra postconditions.
-- Both scalar proofs and both closed callers are present in the swap.
private def substitution (r : Runner) (good call changed : List Nat) : IO Unit := do
  let some (_,blood) := r.executables | return
  let src := "Checks/views/good.blood"
  let full := (r.dir / "guarded.blood").toString
  IO.FS.writeFile full ((← IO.FS.readFile src).replace "requires a < b"
    "requires a < b\n    ensures { result => a <= result && result < b }\n    ensures { result => result.to_u64() == (a.to_u64() + b.to_u64()) / 2 }\n")
  let args := #["--frozen","Checks/views/call.oath","--expect-claim",pin]
  let path := fun name => (r.dir / s!"{name}.ogp").toString
  let mut sides := []
  for (name,file) in [("plain",src),("guarded",full)] do
    let out ← IO.Process.output {cmd := blood, args := #["prove",file,"probe.call"] ++ args ++
      #["--proof","Checks/views/call.proof","--emit-bir","--out",path name]}
    require s!"{name}: scalar link {out.stdout} {out.stderr}" (out.exitCode == 0)
    let bytes := (← Frame.readFile (r.dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat
    let g ← graph r.dir name
    raw r name g true
    require s!"{name}: closed caller" (claim.validate callRequest bytes g &&
      !claim.validate callRequest call g && !claim.validate callRequest changed g)
    sides := sides ++ [bytes]
  let [a,b] := sides | throw (IO.userError "expected two callers")
  require "capture both actual BIR frames" (a == good && a != b)
  let out ← IO.Process.output {cmd := blood, args :=
    #["equiv",src,"probe.call",full,"probe.call"] ++ args ++ #["--budget","0",
      "--left-proof",path "plain","--right-proof",path "guarded","--out",path "ordered"]}
  require s!"ordered comparison {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "ordered"
  raw r "ordered substitution" g true
  let ok := claim.validateSwap callRequest callRequest
  require "ordered caller and leaf" (ok a b g && !ok b a g && !ok a a g &&
    !ok call b g && !ok a call g && !ok changed b g && !ok a changed g &&
    !claim.validateSwap callRequest readRequest a b g)
  let i := g.length-1
  let root := g[i]!
  let unrelated := g.set i {root with spec := [⟨"unrelated",[.con .nat],none⟩], proofs := [[.con .zero]]}
  raw r "well-typed unrelated comparison" unrelated true
  require "missing EqualRuns" (!ok a b unrelated)
  for j in [5,6,7,8,i] do
    raw r s!"damaged substitution segment {j}" (g.set j {g[j]! with
      proofs := g[j]!.proofs.set 0 [.con .zero]}) false

private def points (r : Runner) (read call : List Nat) : IO Unit := do
  let some (_,blood) := r.executables | return
  for (name,target,text,xs,fault) in [
      ("empty","read","[[]]:trap",marked [],Failure.trap .bounds (some 1)),
      ("mismatch","call","[[0]]:1",marked [0],.mismatch 1 0),
      ("denied","call","[[0]]:trap",marked [0],.trap .requiresClause (some 6))] do
    let mut source := s!"Checks/views/{target}.blood"
    let denied := name == "denied"
    if denied then
      let code ← IO.FS.readFile source
      source := (r.dir / "denied.blood").toString
      IO.FS.writeFile source (code.replace "mid(0,2)" "mid(2,2)")
    let path := (r.dir / s!"{name}.ocv").toString
    let out ← IO.Process.output {cmd := blood, args := #["prove",source,s!"probe.{target}",
      "--frozen",s!"Checks/views/{target}.oath","--expect-claim",pin,"--counterexample",text,
      "--proof",s!"Checks/views/{name}.proof","--budget","0","--emit-bir","--out",path]}
    require s!"{name}: Blood counterexample {out.stdout} {out.stderr}"
      (out.exitCode == 1 && out.stdout.startsWith "REFUTED")
    let request := if target == "read" then readRequest else callRequest
    let (bytes,g) ← Counter.check r r.dir name pin claim {request with witness := xs} fault
      (if denied then some (1,some 0) else none)
    if !denied then require name (bytes == (if target == "read" then read else call))
    require s!"{name}: wrong point" (!claim.validateCounter request fault bytes g 128)

def immutableTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let prefixGraph := viewLibrary (← graph dir "views")
  mixed r prefixGraph
  let read ← faultBytes "views/read"
  let call ← faultBytes "views/call"
  let good ← faultBytes "views/good"
  points r read call
  bounds read
  let f ← wire call 10 [(-4,0),(-3,1),(127,1),(167,1),(168,1),(228,0),(228,3),
    (229,1),(230,1),(231,1),(232,1),(234,7),(235,1),(314,3)]
  let wrongArgs := (call.set (f+231) 6).set (f+234) 5
  let swapped ← image wrongArgs
  let k ← frameStart good 10
  let changed := (good.set (k+231) 6).set (k+234) 5
  let other ← image changed
  require "changed caller remains executable" (outcome other (marked [0]) == some (.trap .requiresClause (some 6)))
  substitution r good call changed
  require "caller blame" (outcome swapped (marked [0]) == some (.trap .requiresClause (some 6)))
  let readGraph ← viewFixture prefixGraph "read"
  let callGraph ← viewFixture prefixGraph "call"
  raw r "translator: discarded read" readGraph true
  raw r "translator: wrong verified callee" callGraph true
  let some a := Slice.linkRun read readGraph (readGraph.length-1) | throw (IO.userError "lost read")
  let some b := Slice.linkRun call callGraph (callGraph.length-1) | throw (IO.userError "lost call")
  let some c := Slice.linkRun good callGraph (callGraph.length-1) | throw (IO.userError "lost leaf")
  require "erased read: matches the wrong computation only"
    (readFaultMatches read readGraph && !claim.validate readRequest read readGraph &&
     outcome a.image readRequest.witness == some (.normal 1) &&
     outcome a.image (marked []) == some (.trap .bounds (some 1)) &&
     familyResult a (marked []) == .fault &&
     familyResult {a with body := omitted} (marked []) == .returned 1)
  require "swapped leaf: valid proof for a different callee"
    (callFaultMatches call good callGraph && !claim.validate callRequest call callGraph &&
     claim.validate callRequest good callGraph && !callFaultMatches good good callGraph &&
     !callFaultMatches wrongArgs good callGraph &&
     outcome b.image callRequest.witness == some (.normal 1) &&
     outcome c.image callRequest.witness == some (.normal 1) &&
     outcome b.image (marked [0]) == some (.normal 0) &&
     outcome c.image (marked [0]) == some (.normal 1) &&
     familyResult b (marked [0]) == .returned 0 && familyResult c (marked [0]) == .returned 1)
  IO.println "Checked Library framing, bounds, caller blame, discarded read and substituted callee"
  if r.executables.isSome then IO.println "Checked OCV3 points and ordered substitution on fresh links"

end Checks.Views
