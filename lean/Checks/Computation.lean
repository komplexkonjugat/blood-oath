import Checks.Runner

namespace Checks
open Oath Oath.Term

private def signatures (r : Runner) : IO Unit := do
  let all : List Prim := [.nat,.zero,.succ,.natElim,.vector,.nil,.cons,.vecElim,
    .id,.refl,.idElim,.sigma,.pair,.first,.second,.bool,.yes,.no,.boolElim,
    .boolElim1,.list,.empty,.link,.listElim,.listElim1]
  require "signature order" (all.map Prim.ctorIdx == List.range 25)
  for c in all do
    r.term s!"signature {repr c}" true (signature c) (con c)
    r.term s!"mistyped {repr c}" false (univ 1) (con c)
  let some (ty,_) := (infer [] .start maxDepth [] (univ 31)).run 100
    | throw (IO.userError "universe inference")
  require "U 31 : U 32 internally" (ty.val == univ 32)
  r.term "U 32 on the wire" false (univ 32) (univ 31)

private def substitution (r : Runner) : IO Unit := do
  let n := con .nat
  let v := con .vector ⋆ n
  let s := con .succ
  let term := lam (v ⋆ ♯0) (lam (v ⋆ ♯1) ♯2)
  let arg := s ⋆ ♯0
  let result := lam (v ⋆ arg) (lam (v ⋆ (s ⋆ ♯1)) (s ⋆ ♯2))
  let some (substituted,_) := (substituteMany term [arg]).run 10000
    | throw (IO.userError "substitution under binders")
  require "three occurrences at depths 0,1,2" (substituted.val == result)
  -- The internal test works in context x : Nat. Close it over x for replay.
  let ty := n ⇒' (v ⋆ arg) ⇒' (v ⋆ (s ⋆ ♯1)) ⇒' n
  r.computes "compound substitution" ty (lam n (lam n term ⋆ arg)) (lam n result)
  let nested := lam (v ⋆ ♯1) (lam (v ⋆ ♯2) ♯3)
  r.computes "batch under dependent binders" ty
    (lam n (lam n (lam n nested) ⋆ arg ⋆ con .zero)) (lam n result)
  let under := lam n ♯1
  let some (lifted,_) := (substituteMany under [♯0]).run 1000 | throw (IO.userError "lift")
  require "lift across one binder" (lifted.val == under)
  -- Exercise the raw rewrite separately from typing. Preserve the local,
  -- use the last actual first, lift both copies, lower the outer index.
  let batch := substituteMany (lam n (♯0 ⋆ ♯1 ⋆ ♯2 ⋆ ♯2 ⋆ ♯3)) [con .zero,arg]
  -- Eleven syntax visits plus one for Zero and three for each lifted Succ.
  let some (out,0) := batch.run 18 | throw (IO.userError "simultaneous substitution")
  require "cutoff and argument order" (out.val == lam n (♯0 ⋆ con .zero ⋆ (s ⋆ ♯1) ⋆ (s ⋆ ♯1) ⋆ ♯1))
  require "metered replacement" (batch.run 17).isNone
  let some (empty,0) := (substituteMany term []).run 0 | throw (IO.userError "empty batch")
  require "no pending substitution" (empty.val == term)

private def spines (r : Runner) : IO Unit := do
  let n := con .nat
  let z := con .zero
  for k in [1,2,6,7,8,12,16,17] do
    let first := (List.range k).foldl (fun b _ => lam n b) (var (k-1))
    let use := fun x => (List.range (k-1)).foldl (fun f _ => f ⋆ z) (first ⋆ x)
    let goal := fun y => n ⇒' con .id ⋆ n ⋆ use ♯0 ⋆ y
    let refl := fun y => lam n (con .refl ⋆ n ⋆ y)
    r.term s!"{k} arguments under a binder" true (goal ♯0) (refl ♯0)
    r.term s!"{k} arguments cannot capture the first" false (goal z) (refl z)
    let bad := (List.range (k-1)).foldl (fun f _ => f ⋆ z) first ⋆ con .yes
    r.term s!"{k} arguments check the last domain" false n bad
  let poly := lam (univ 0) (lam ♯0 ♯0)
  let nn := n ⇒' n
  let identity := lam n ♯0
  r.computes "partial application" nn (poly ⋆ n) identity
  let full := poly ⋆ nn ⋆ identity ⋆ z
  r.computes "expose Pi and lambda after substitution" n full z
  r.term "overapply a nonfunction" false n (full ⋆ z)
  let choose := lam (univ 0) (lam ♯0 (lam (con .id ⋆ ♯1 ⋆ ♯0 ⋆ ♯0) ♯1))
  r.computes "domain depends on two earlier arguments" n (choose ⋆ n ⋆ z ⋆ (con .refl ⋆ n ⋆ z)) z
  r.term "wrong dependent argument" false n (choose ⋆ n ⋆ z ⋆ (con .refl ⋆ n ⋆ (con .succ ⋆ z)))
  -- The result of the next batch has to compute before the third
  -- application. Test both a Pi in synthesis and a lambda in conversion.
  let b := con .bool
  let family := con .boolElim1 ⋆ lam b (univ 0) ⋆ nn ⋆ n
  r.computes "iota exposes Pi" n (poly ⋆ (family ⋆ con .yes) ⋆ identity ⋆ z) z
  r.term "iota exposes Nat" false n (poly ⋆ (family ⋆ con .no) ⋆ z ⋆ z)
  let select := lam n (lam b (con .boolElim ⋆ lam b nn ⋆ lam n ♯2 ⋆ identity ⋆ ♯0))
  for (flag,value) in [(con .yes,♯0),(con .no,z)] do
    r.computes "iota between beta steps" nn (lam n (select ⋆ ♯0 ⋆ flag ⋆ z)) (lam n value)

  -- A checked theorem can have the same type and proof as a definition,
  -- but its two applications must remain stuck during conversion.
  let ty := (emit (n ⇒' n ⇒' n) #[]).toList
  let body := (emit (lam n (lam n ♯1)) #[]).toList
  let lhs := glob 0 ⋆ z ⋆ (con .succ ⋆ z)
  let law : Oath.Declaration := ⟨"law",(emit (con .id ⋆ n ⋆ lhs ⋆ z) #[]).toList,none⟩
  let refl := (emit (con .refl ⋆ n ⋆ z) #[]).toList
  r.raw "transparent lambda spine" true [⟨"first",ty,some body⟩,law] [refl]
  r.raw "opaque lambda spine" false [⟨"first",ty,none⟩,law] [body,refl]
    false "term does not inhabit the declared type"

-- Comparing the first arguments of the two calls to discard2 would
-- demand a walk over 65,535 successors. Check their types, then let
-- the common definition discard them without forcing either one.
private def discarded (r : Runner) : IO Unit := do
  let n := con .nat
  let z := con .zero
  let s := con .succ
  let fold := fun base step => con .natElim ⋆ lam n n ⋆ base ⋆ lam n (lam n step)
  let defn := fun name ty body =>
    Oath.Declaration.mk name (emit ty #[]).toList (some (emit body #[]).toList)
  let spec := [
    defn "plus" (n ⇒' n ⇒' n) (lam n (lam n (fold ♯0 (s ⋆ ♯0) ⋆ ♯1))),
    defn "capacity" (n ⇒' n) (lam n (fold z (s ⋆ (glob 0 ⋆ ♯0 ⋆ ♯0)) ⋆ ♯0)),
    defn "walk" (n ⇒' n) (lam n (fold z ♯0 ⋆ ♯0)),
    defn "discard2" (n ⇒' n ⇒' n) (lam n (lam n z))]
  let sixteen := (List.range 16).foldl (fun x _ => s ⋆ x) z
  for (input,ok) in [(sixteen,true),(con .yes,false)] do
    let lhs := glob 3 ⋆ (glob 2 ⋆ (glob 1 ⋆ input)) ⋆ z
    let rhs := glob 3 ⋆ z ⋆ z
    let claim := (emit (con .id ⋆ n ⋆ lhs ⋆ rhs) #[]).toList
    r.raw "discard2(walk(capacity(16)), 0) == discard2(0, 0)" ok
      (spec ++ [⟨"law",claim,none⟩]) [(emit (con .refl ⋆ n ⋆ lhs) #[]).toList]

def computation (r : Runner) : IO Unit := do
  signatures r
  substitution r
  spines r
  discarded r
  let n := con .nat
  let b := con .bool
  let z := con .zero
  let s := con .succ
  let one := s ⋆ z
  let two := s ⋆ one
  let recN := con .natElim ⋆ lam n n ⋆ z
  r.computes "predecessor" n (recN ⋆ lam n (lam n ♯1) ⋆ two) one
  r.computes "recursive result" n (recN ⋆ lam n (lam n (s ⋆ ♯0)) ⋆ two) two
  let l := con .list ⋆ n
  let nil := con .empty ⋆ n
  let xs := con .link ⋆ n ⋆ two ⋆ nil
  let fold := con .listElim ⋆ n
  let get := fun ty x => lam n (lam l (lam ty x))
  r.computes "list head" n (fold ⋆ lam l n ⋆ z ⋆ get n ♯2 ⋆ xs) two
  r.computes "list tail" l (fold ⋆ lam l l ⋆ xs ⋆ get l ♯1 ⋆ xs) nil
  r.computes "list length" n (fold ⋆ lam l n ⋆ z ⋆ get n (s ⋆ ♯0) ⋆ xs) one
  let v := con .vector ⋆ n
  let empty := con .nil ⋆ n
  let vec := con .cons ⋆ n ⋆ z ⋆ two ⋆ empty
  let elim := fun ty => con .vecElim ⋆ n ⋆ lam n (lam (v ⋆ ♯0) ty)
  let step := fun ty x => lam n (lam n (lam (v ⋆ ♯1) (lam ty x)))
  for (field,expected) in [(♯3,z),(♯2,two),(♯0,one)] do
    r.computes "vector step" n (elim n ⋆ one ⋆ step n field ⋆ one ⋆ vec) expected
  let nn := n ⇒' n
  let fnStep := step nn (lam n (♯1 ⋆ (s ⋆ ♯0)))
  r.computes "seventh argument" n (elim nn ⋆ lam n ♯0 ⋆ fnStep ⋆ one ⋆ vec ⋆ two) (s ⋆ two)
  r.term "Cons at wrong index" false n (elim n ⋆ one ⋆ step n ♯0 ⋆ z ⋆ vec)
  let choose := con .boolElim1 ⋆ lam b (univ 0) ⋆ n ⋆ b
  for (flag,value,wrong) in [(con .yes,z,con .no),(con .no,con .no,z)] do
    r.term "large Boolean elimination" true (choose ⋆ flag) value
    r.term "other Boolean branch" false (choose ⋆ flag) wrong
  let large := con .listElim1 ⋆ n ⋆ lam l (univ 0) ⋆ b ⋆ get (univ 0) ♯0
  r.term "large list elimination" true (large ⋆ (con .link ⋆ n ⋆ z ⋆ nil)) (con .no)
  r.term "large list wrong type" false (large ⋆ xs) z
  let pair := con .pair ⋆ n ⋆ lam n b ⋆ z ⋆ con .yes
  r.computes "first" n (con .first ⋆ n ⋆ lam n b ⋆ pair) z
  let family := lam n (v ⋆ ♯0)
  let dep := con .pair ⋆ n ⋆ family ⋆ z ⋆ empty
  r.computes "dependent second" (v ⋆ z) (con .second ⋆ n ⋆ family ⋆ dep) empty
  let path := con .id ⋆ n ⋆ z
  let j := con .idElim ⋆ n ⋆ z ⋆ lam n (lam (path ⋆ ♯0) n)
  r.computes "based J at reflexivity" n (j ⋆ z ⋆ z ⋆ (con .refl ⋆ n ⋆ z)) z
  let constZero := lam n z
  r.computes "common callee discards its argument" n (constZero ⋆ one) (constZero ⋆ two)
  let eta := con .id ⋆ nn ⋆ ♯0 ⋆ lam n (♯1 ⋆ ♯0)
  r.term "no function eta" false (nn ⇒' eta) (lam nn (con .refl ⋆ nn ⋆ ♯0))
  let sigma := con .sigma ⋆ n ⋆ family
  let rebuilt := con .pair ⋆ n ⋆ family ⋆ (con .first ⋆ n ⋆ family ⋆ ♯0) ⋆
    (con .second ⋆ n ⋆ family ⋆ ♯0)
  r.term "no pair eta" false (sigma ⇒' con .id ⋆ sigma ⋆ ♯0 ⋆ rebuilt)
    (lam sigma (con .refl ⋆ sigma ⋆ ♯0)) "term does not inhabit the declared type"
  r.computes "rebuild a concrete pair" sigma dep (lam sigma rebuilt ⋆ dep)
  let impossible := con .id ⋆ b ⋆ con .yes ⋆ con .no
  r.term "no equality reflection" false (impossible ⇒' impossible)
    (lam impossible (con .refl ⋆ b ⋆ con .yes))
  require "one conversion tick" (((equal [] .start maxDepth z z).run 1).isNone)
  let some (.yes _,left) := (equal [] .start maxDepth z (constZero ⋆ two)).run 1000
    | throw (IO.userError "caller gas")
  require "consumed gas" (left < 1000)
  -- Identity and congruence can miss. Exhaustion in the speculative
  -- argument comparison must abort even when the head ignores the argument.
  let compare := equal [] .start maxDepth (constZero ⋆ one) (constZero ⋆ two)
  let some (.yes _,unused) := compare.run 1000 | throw (IO.userError "fallback")
  require "fallback fuel" ((compare.run (1000-unused)).isSome && (compare.run (999-unused)).isNone)
  let some (.miss,_) := (equal [] .start maxDepth z n).run 100
    | throw (IO.userError "ordinary mismatch")
  require "not a sort" ((do sort [] .start (← infer [] .start maxDepth [] (lam n ♯0 ⋆ z)) :
    Checked (fun i => Ty [] [] (lam n ♯0 ⋆ z) (univ i))).run 1000 |>.isNone)
  IO.println "Checked 25 signatures, computation, substitution and conversion safeguards"

end Checks
