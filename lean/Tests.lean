import Checks.Framing
import Checks.Conversion
import Checks.Computation
import Checks.Graph
import Checks.Calls
import Checks.Owned
import Checks.Words
import Checks.PrimeTests
import Checks.Immutable
import Checks.SearchTests
import Checks.DifferenceTests
import Oath.Examples

/- Run standalone, or give the release proofs directory and optionally
   the Blood executable. Both checkers then receive the *same* bytes. -/
open Oath Oath.Term Checks

private def rawTests (r : Runner) : IO Unit := do
  let n := con .nat
  let z := con .zero
  let b := con .bool
  let t := con .yes
  let u := univ 0
  let refl := con .refl ⋆ n ⋆ z
  let id := con .id ⋆ n ⋆ z
  r.raw "definition and opaque reuse" true Examples.spec Examples.evidence
  r.raw "opaque delta" false (Examples.spec ++ [Examples.unfoldOpaque])
    (Examples.evidence ++ [Examples.evidence[2]!])
  let ty : Declaration := ⟨"Alias",[.univ 0],none⟩
  let elem : Declaration := ⟨"elem",[.glob 0],none⟩
  let ident : Declaration := ⟨"ident",[.glob 0,.pi 0 0],none⟩
  let fnProof : Terms := [.glob 0,.var 0,.lam 0 1]
  r.raw "opaque type used abstractly" true [ty,ident] [[.con .nat],fnProof]
  r.raw "opaque type cannot reveal Nat" false [ty,ident,elem] [[.con .nat],fnProof,[.con .zero]]
    false "term does not inhabit the declared type"
  r.raw "transparent type reveals Nat" true [{ty with definition := some [.con .nat]},ident,elem]
    [fnProof,[.con .zero]]
  r.raw "missing proof" false Examples.spec Examples.evidence.tail
  r.raw "surplus proof" false Examples.spec (Examples.evidence ++ [[.con .zero]])
  r.raw "surplus tables" false Examples.natGoal [[.con .zero],[.con .zero]]
  r.raw "ignored Boolean branch" false Examples.natGoal [Examples.badBranch]
  r.raw "vector of the wrong length" false Examples.oneVector [[.con .nil,.con .nat,.app 0 1]]
  r.raw "empty module" false [] [] true
  for i in [1,2,0xffffffff] do
    r.raw "self or forward global" false Examples.spec ([.glob i] :: Examples.evidence.tail)
  r.raw "self in definition" false [⟨"bad",[.con .nat],some [.glob 0]⟩] []
  r.raw "forward reference in statement" false [⟨"bad",[.glob 1],some [.con .zero]⟩] []
  r.term "small Nat" true u n
  r.term "closed numeral" true n z
  r.term "noncumulative" false (univ 1) n
  r.term "not a type" false z z
  r.term "free variable" false n (var 0)
  r.term "self reference" false n (glob 0)
  r.term "contradiction" false (con .id ⋆ b ⋆ t ⋆ con .no) (con .refl ⋆ b ⋆ t)
  r.term "Π maximum" true (univ 1) (u ⇒' ♯0)
  r.term "predicative Π" false u (u ⇒' ♯0)
  r.term "Π maximum on right" true (univ 1) (n ⇒' u)
  r.term "large Π range" false u (n ⇒' u)
  r.term "predicative Σ" false u (con .sigma ⋆ u ⋆ lam u ♯0)
  r.term "large Σ range" false u (con .sigma ⋆ n ⋆ lam n u)
  r.term "predicative Id" false u (con .id ⋆ u ⋆ n ⋆ n)
  r.term "capture avoidance" true (u ⇒' ♯0 ⇒' n ⇒' ♯2) (lam u (lam ♯0 (lam n ♯1)))
  r.term "captured argument" false (u ⇒' ♯0 ⇒' n ⇒' ♯2) (lam u (lam ♯0 (lam n ♯0)))
  for i in [0,1,2,30,31] do
    r.term "universe self-typing" false (univ i) (univ i)
    if i < 31 then r.term "universe successor" true (univ (i+1)) (univ i)
  for c in [.boolElim,Prim.boolElim1] do
    let choose := con c ⋆ lam b u ⋆ n
    r.term "Boolean motive level" (c == .boolElim1) u (choose ⋆ b ⋆ t)
    r.term "bad ignored Boolean branch" false u (choose ⋆ z ⋆ t)
  let list := con .list ⋆ n
  let empty := con .empty ⋆ n
  for c in [.listElim,Prim.listElim1] do
    let recursor := con c ⋆ n ⋆ lam list u ⋆ n
    let step := fun x => lam n (lam list (lam u x))
    r.term "list motive level" (c == .listElim1) u (recursor ⋆ step n ⋆ empty)
    r.term "bad ignored list step" false u (recursor ⋆ step z ⋆ empty)
    r.term "bad list base" false u (con c ⋆ n ⋆ lam list u ⋆ z ⋆ step n ⋆ empty)
    r.term "wrong list parameter" false u (recursor ⋆ step n ⋆ (con .empty ⋆ b))
  let j := con .idElim ⋆ n ⋆ z
  r.term "based J" true n (j ⋆ lam n (lam (id ⋆ ♯0) n) ⋆ z ⋆ z ⋆ refl)
  r.term "fixed J endpoint" false n (j ⋆ lam n (lam (id ⋆ z) n) ⋆ z ⋆ z ⋆ refl)
  r.term "wrong J endpoint" false n (j ⋆ lam n (lam (id ⋆ ♯0) n) ⋆ z ⋆ (con .succ ⋆ z) ⋆ refl)
  r.term "large J motive" false u (j ⋆ lam n (lam (id ⋆ ♯0) u) ⋆ n ⋆ z ⋆ refl)
  r.term "large Nat motive" false u (con .natElim ⋆ lam n u ⋆ n ⋆ lam n (lam u ♯0) ⋆ z)
  let vec := con .vector ⋆ n
  let motive := fun x => lam n (lam (vec ⋆ ♯0) x)
  let branch := fun x => lam n (lam n (lam (vec ⋆ ♯1) (lam x ♯0)))
  let elim := con .vecElim ⋆ n
  let small := elim ⋆ motive n ⋆ z ⋆ branch n
  r.term "vector base" true n (small ⋆ z ⋆ (con .nil ⋆ n))
  r.term "ignored vector index" false n (small ⋆ (con .succ ⋆ z) ⋆ (con .nil ⋆ n))
  r.term "wrong vector parameter" false n (small ⋆ z ⋆ (con .nil ⋆ b))
  r.term "large vector motive" false u (elim ⋆ motive u ⋆ n ⋆ branch u ⋆ z ⋆ (con .nil ⋆ n))
  let pair := con .pair ⋆ n ⋆ lam n n ⋆ z ⋆ z
  r.term "wrong projection family" false b (con .second ⋆ n ⋆ lam n b ⋆ pair)
  r.term "wrong projection type" false b (con .first ⋆ b ⋆ lam b n ⋆ pair)
  let claim : Oath.Module := [⟨"n",[.con .nat],none⟩]
  -- The root is closed. Inaccessible nodes still have structural bounds,
  -- but do not have a binder context in which to synthesize a type.
  r.raw "unused boundary indices" true claim [[.var 127,.univ 31,.con .zero]]
  for bad in [Node.glob 0,.glob 0xffffffff,.app 0 0,.pi 0 1,.lam 1 0,.univ 32,.var 128,.var 0xffffffff] do
    r.raw "ignored invalid proof edge" false claim [[bad,.con .zero]]
    r.raw "ignored invalid statement edge" false [⟨"n",[bad,.con .nat],none⟩] [[.con .zero]]
    r.raw "ignored invalid definition edge" false [⟨"n",[.con .nat],some [bad,.con .zero]⟩] []
  -- The second occurrence of Succ #0 is under a Boolean binder.
  let shared : Terms := [.con .nat,.con .bool,.con .zero,.con .succ,.var 0,
    .app 3 4,.lam 0 5,.lam 1 5,.pi 0 0,.pi 1 0,.lam 9 2,.lam 8 10,.app 11 6,.app 12 7]
  r.raw "shared syntax under different domains" false claim [shared]
  let identities : Terms := [.con .nat,.con .bool,.con .zero,.var 0,.pi 0 0,.pi 1 1,
    .lam 5 2,.lam 4 6,.lam 0 3,.lam 1 3,.app 7 8,.app 10 9]
  r.raw "shared identity variable in two domains" true claim [identities]
  let escapes : Terms := [.con .nat,.con .zero,.var 1,.pi 0 0,.pi 0 3,.lam 3 1,.lam 4 5,
    .lam 0 2,.lam 0 7,.app 6 8,.app 9 7]
  r.raw "shared variable escapes at smaller depth" false claim [escapes] false "unbound variable"
  r.raw "omega" false claim [[.con .nat,.var 0,.app 1 1,.lam 0 2,.app 3 3]]
  r.raw "out of range domain" false [⟨"bad",[.con .nat,.pi 0 0xffffffff],none⟩] [[.con .nat]]
  let deep := (List.range 128).foldl (fun a i => a ++ [Node.app i i]) [.con .zero]
  r.raw "shared DAG depth" false claim [deep] false "checking resource limit"
  r.term "deep successor" false n ((List.range 128).foldl (fun x _ => con .succ ⋆ x) z)
  -- A shallow, well-typed DAG with two references to the preceding root
  -- at each step. Synthesis must meter visits even to already seen nodes.
  let first : Array Node := #[.con .nat,.var 1,.lam 0 1,.lam 0 2,.con .zero]
  let tree := fun depth => (List.range depth).foldl (fun (a : Array Node) _ =>
    (a.push (.app 3 (a.size-1))).push (.app a.size (a.size-1))) first
  r.raw "small shared term" true claim [(tree 8).toList]
  r.raw "work limit on shallow sharing" false claim [(tree 19).toList] false "checking resource limit"
  IO.println "Checked raw syntax, universe, computation, scope and opacity cases"

private def forgeries : List (String × List String) := [
  ("counter_sorts",["multiplicity","insertion_ties","injected","merge_length","merge_ties"]),
  ("counter_search",["lower_prefix","upper_suffix","first_equal","strict_step","empty_gap",
    "comparison_bound","honest_count"]),
  ("counter_index",["all_matches"])]

private def corpus (r : Runner) (dir : System.FilePath) : IO Unit := do
  for name in ["paths","foundations","sorting","search","index","access","ties","probes",
      "examples","counter_sorts","counter_search","counter_index","flags","halves",
      "unsigned","execution","bridge","midpoint","midpoint_u32","remaining","iteration","first","countdown","recede"] do
    let s ← Frame.readFile (dir / s!"{name}.ocs")
    let p ← Frame.readFile (dir / s!"{name}.ocp")
    r.check name true (s,p)
    let .ok (m,ps) := Frame.decode s p | throw (IO.userError name)
    let some (⟨E,valid⟩,left) := (checkDecls [] .start m ps).run 2000000
      | throw (IO.userError s!"{name}: prefix check failed")
    let cost := 2000000-left
    if name == "counter_index" then
      -- Keep the release regression bound separate from the milestone budget.
      require "counter_index fuel regression" (cost ≤ 976000)
      require "counter_index fuel ceiling" (checkModule 1100000 m ps)
    require s!"{name}: exact fuel" (checkModule cost m ps && !checkModule (cost-1) m ps)
    if let some (lean,_) := r.executables then
      for (fuel,code) in [(cost,0),(cost-1,1)] do
        let out ← IO.Process.output {cmd := lean, args := #[(dir / s!"{name}.ocs").toString,
          (dir / s!"{name}.ocp").toString,"--fuel",toString fuel]}
        require s!"{name}: CLI fuel {fuel}" (out.exitCode == code &&
          (if code == 0 then out.stdout.startsWith "CHECKED" else out.stderr.startsWith "REJECTED (checker)"))
    IO.println s!"Checked {name}: {m.length} declarations / {ps.length} proofs / {cost} Lean fuel"
    if name == "midpoint" || name == "midpoint_u32" then
      require name (m.length == 128 && ps.length == 83 && m[125]?.any (·.name == "all_widths"))
      for i in [0,79,80,81,82] do
        r.raw s!"{name}: invalid proof {i}" false m (ps.set i [.con .zero]) false
          "term does not inhabit the declared type"
      r.raw s!"{name}: missing witness" false m ps.dropLast
    if name == "remaining" then
      require name (m.length == 127 && ps.length == 82)
      for i in [80,81] do
        r.raw s!"{name}: invalid proof {i}" false m (ps.set i [.con .zero]) false
          "term does not inhabit the declared type"
      r.raw s!"{name}: missing witness" false m ps.dropLast
    if name == "first" then
      require name (m.length == 150 && ps.length == 95 &&
        m[146]?.any (fun d => d.name == "visit" && d.definition.isSome) &&
        m[147]?.any (fun d => d.name == "progress" && d.definition.isNone))
      for i in [91,92,93,94] do
        r.raw s!"scan: invalid proof {i}" false m (ps.set i [.con .zero]) false
          "term does not inhabit the declared type"
      r.raw "scan: missing witness" false m ps.dropLast
    if name == "countdown" then
      require name (m.length == 221 && ps.length == 158 && cost == 318988)
      for i in [153,156,157] do
        r.raw s!"loop: invalid proof {i}" false m (ps.set i [.con .zero]) false
          "term does not inhabit the declared type"
      r.raw "loop: missing witness" false m ps.dropLast
    if name == "recede" then
      require name (m.length == 242 && ps.length == 166 && cost == 567732)
      for i in [158,163,164,165] do
        r.raw s!"recursion: invalid proof {i}" false m (ps.set i [.con .zero]) false
          "term does not inhabit the declared type"
      r.raw "recursion: missing witness" false m ps.dropLast
    for (root,claims) in forgeries do
      if root != name then continue
      for claim in claims do
        let goal := m.findIdx (·.name == claim)
        let actual := m.findIdx (·.name == "actual_" ++ claim)
        require claim (goal < m.length && actual < m.length && m.any (·.name == "refute_" ++ claim))
        -- Reproduce the final declaration's check with the exact remaining
        -- gas. A valid statement and a well-typed citation must disagree at
        -- the final comparison, even for the expensive counter_index prefix.
        let v := valid.valid .start
        let compare := do
          tick
          let _ ← sort E v (← infer E v maxDepth [] (glob goal))
          let d ← infer E v maxDepth [] (glob actual)
          return match ← equal E v maxDepth d.val (glob goal) with
            | .miss => true
            | .yes _ => false
        let some (true,gas) := compare.run left
          | throw (IO.userError s!"expected a conversion mismatch: {claim}")
        require s!"{claim}: remaining fuel" (gas > 0)
        r.raw claim false (m ++ [⟨"mistaken",[.glob goal],none⟩]) (ps ++ [[.glob actual]])
          false "term does not inhabit the declared type"
  IO.println "Rejected 13 mistaken claims with matching subject and checksum"

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  if args.length > 2 then throw (IO.userError "usage: oath-tests [PROOFS_DIR [BLOOD_OATH]]")
  let bin := (← IO.appPath).parent.getD "." / "oath-replay"
  let r : Runner := ⟨dir,args[1]?.map fun cmd => (bin.toString,cmd),← IO.mkRef 0⟩
  rawTests r
  computation r
  conversion r
  framing r
  graphTests r
  if let some path := args.head? then
    corpus r path
    graphCorpus r path
    scalarTests r path
    loopTests r path
    callTests r path
    Owned.tests r path
    WordCases.tests r path
    Primes.tests r path
    Views.immutableTests r path
    Search.tests r path
    Difference.tests r path
  let count ← r.count.get
  if r.executables.isSome then IO.println s!"Lean and Blood CLI verdicts agree on {count} pairs"
  else IO.println s!"Lean checked {count} pairs"
