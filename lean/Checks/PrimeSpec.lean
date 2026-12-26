import Oath.BIR.Counter
import Oath.BIR.Equiv

/- A consumer's specification of inclusive prime counting. No divisor
   cutoff, sieve state or instruction from either implementation occurs
   here. The same interpretation works at either domain boundary. -/
namespace Checks.Primes
open Oath Oath.Term Oath.BIR

def Composite (t : Nat) : Prop :=
  ∃ a b, 2 ≤ a ∧ a ≤ t ∧ 2 ≤ b ∧ b ≤ t ∧ t = a*b

def Prime (t : Nat) := 2 ≤ t ∧ ¬Composite t

private def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => f i || anyBelow f i

private theorem any_true (f : Nat → Bool) (k : Nat) :
    anyBelow f k = true ↔ ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => simp [anyBelow]
  | succ k ih =>
    rw [anyBelow,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨k,Nat.lt_succ_self k,h⟩
      · exact ⟨i,Nat.lt_succ_of_lt hi,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact .inl h
      · exact .inr ⟨i,lt,h⟩

private def pairs (k : Nat) :=
  anyBelow (fun i => anyBelow (fun j => decide (k+1 = (i+2)*(j+2))) k) k

theorem pairs_iff (k : Nat) : pairs k = true ↔ Composite (k+1) := by
  simp only [pairs,any_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i+2,j+2,by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨a,b,ha,ua,hb,ub,h⟩
    refine ⟨a-2,by omega,b-2,by omega,?_⟩
    rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,h]

def primeSucc (k : Nat) := decide (2 ≤ k+1) && !pairs k

theorem primeSucc_iff (k : Nat) : primeSucc k = true ↔ Prime (k+1) := by
  simp only [primeSucc,Prime,Bool.and_eq_true,decide_eq_true_eq,← pairs_iff]
  cases pairs k <;> simp

def count : Nat → Nat
  | 0 => 0
  | k+1 => if primeSucc k then count k + 1 else count k

theorem recurrence : count 0 = 0 ∧ ∀ k,
    (Prime (k+1) → count (k+1) = count k + 1) ∧ (¬Prime (k+1) → count (k+1) = count k) := by
  refine ⟨rfl,fun k => ?_⟩
  rw [count,← primeSucc_iff]
  exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩

-- Each existential is a Nat fold. Inside its test, #0 is the Boolean
-- accumulated so far and #1 is the zero-based factor index.
private def search (test n : Term) :=
  inductionN B F (lam N (lam B (glob 11 ⋆ B ⋆ test ⋆ Y ⋆ ♯0))) n

private def equation (k i j : Term) :=
  glob 37 ⋆ (S ⋆ k) ⋆ (glob 127 ⋆ (S ⋆ (S ⋆ i)) ⋆ (S ⋆ (S ⋆ j)))

private def step :=
  let composite := search (search (equation ♯5 ♯3 ♯1) ♯3) ♯1
  let test := glob 16 ⋆ lessEq (numeral 2) (S ⋆ ♯1) ⋆ (glob 82 ⋆ composite)
  lam N (lam N (glob 11 ⋆ N ⋆ test ⋆ (S ⋆ ♯0) ⋆ ♯0))

def claim (target : String) (limit : Nat) : Frozen :=
  ⟨("oath_input:" ++ target).toList.map Char.toNat,
   lam N (lessEq ♯0 (compact limit)),lam N (inductionN N Z step ♯0),6⟩

private theorem search_denotes (l : Library D) (test : Term) (f : Nat → Bool)
    (meaning : ∀ i prev, Truth D (sub (pushMany [prev,numeral i]) test) (f i)) (n : Nat) :
    Truth D (search test (numeral n)) (anyBelow f n) := by
  induction n with
  | zero => exact .root .nz
  | succ n ih =>
    let tail := search test (numeral n)
    let next := lam N (lam B (glob 11 ⋆ B ⋆ test ⋆ Y ⋆ ♯0))
    have h : Conv D (search test (numeral (n+1))) (next ⋆ numeral n ⋆ tail) := .root .ns
    refine h.trans ((two (Red.refl (a := next)) (numeral n) tail).conv.trans ?_)
    refine (l.choose B (meaning n tail) Y tail).trans ?_
    rw [anyBelow]
    cases f n
    · exact ih
    · exact .refl _

private theorem lift_num (n : Nat) : shift 1 (numeral n) = numeral n :=
  (numeral_closed n).rename _

private theorem pairs_denote (l : Signed D) (k : Nat) :
    Truth D (search (search (equation (numeral k) ♯3 ♯1) (numeral k)) (numeral k)) (pairs k) := by
  refine search_denotes l.base _ _ (fun i seen => ?_) k
  simp only [search,inductionN,equation,N,B,F,Y,S,sub,up,pushMany,push,sub_numeral,lift_num]
  refine search_denotes l.base (equation (numeral k) (numeral i) ♯1) _ (fun j found => ?_) k
  simp only [equation,S,sub,sub_numeral]
  exact l.base.same (m := k+1) (.refl _) (l.product (m := i+2) (n := j+2) (.refl _) (.refl _))

theorem count_denotes (l : Signed D) (n : Nat) :
    Denotes D (inductionN N Z step (numeral n)) (count n) := by
  induction n with
  | zero => exact .root .nz
  | succ k ih =>
    let tail := inductionN N Z step (numeral k)
    have h : Conv D (inductionN N Z step (numeral (k+1))) (step ⋆ numeral k ⋆ tail) := .root .ns
    refine h.trans ((two (Red.refl (a := step)) (numeral k) tail).conv.trans ?_)
    have test := l.base.both (l.base.le (m := 2) (n := k+1) (.refl _) (.refl _))
      (l.base.neg (pairs_denote l k))
    simp only [search,inductionN,equation,N,B,F,Y,S,sub,up,pushMany,push,sub_numeral,lift_num]
    refine (l.base.choose N test (S ⋆ tail) tail).trans ?_
    rw [count]
    unfold primeSucc
    split
    · exact .arg S ih
    · exact ih

theorem interprets (target : String) (limit : Nat) :
    (claim target limit).Interprets (fun n => decide (n ≤ limit)) count := by
  intro D l n
  constructor
  · refine (Conv.root .beta).trans ?_
    simp only [inst,sub,sub_compact]
    exact l.base.le (.refl _) (l.supported.number limit)
  · exact (Conv.root .beta).trans (count_denotes l n)

theorem adequate (target : String) (limit : Nat) (ok : checkGraph fuel g = true)
    (valid : (claim target limit).validate bytes g = true) :
    ∃ p, decode bytes = some p ∧ (claim target limit).Adequate (fun n => decide (n ≤ limit)) count p :=
  (claim target limit).checkGraph_adequate (interprets target limit) ok valid

-- Both ordered implementations have to meet the full domain. No proof
-- about the restricted byte sieve supplies either premise.
def fullPair (a b : String) : Oath.BIR.Equiv :=
  let l := claim a 10000000
  let r := claim b 10000000
  ⟨l.domain,l.function,l.name,r.name,l.witness,r.witness⟩

theorem substitution (a b : String) (ok : checkGraph fuel g = true)
    (valid : (fullPair a b).validate first second g = true) :
    ∃ p q, decode first = some p ∧ decode second = some q ∧
      (fullPair a b).Adequate p q (fun n => decide (n ≤ 10000000)) count :=
  (fullPair a b).checkGraph_adequate (interprets a 10000000) ok valid

theorem refuted (target : String) (ok : checkGraph fuel g = true)
    (valid : (claim target 1000000).validateCounter 6 (.mismatch 3 4) bytes g steps = true) :
    count 6 = 3 ∧ (∃ p, decode bytes = some p ∧ Completes p .frozen (inputs 6 0) (.normal 4)) ∧
    ∀ k candidate, checkGraph k candidate = true → (claim target 1000000).validate bytes candidate = false := by
  obtain ⟨⟨p,dec,_,run,_⟩,refusal⟩ := (claim target 1000000).checkGraph_refutes
    (interprets target _) ok valid
  exact ⟨by decide +kernel,⟨p,dec,run⟩,refusal⟩

theorem mask_refuted (target : String) (ok : checkGraph fuel g = true)
    (valid : (claim target 10000000).validateCounter 9 (.mismatch 4 5) bytes g steps = true) :
    count 9 = 4 ∧ (∃ p, decode bytes = some p ∧ Completes p .frozen (inputs 9 0) (.normal 5)) ∧
    ∀ k candidate, checkGraph k candidate = true → (claim target 10000000).validate bytes candidate = false := by
  obtain ⟨⟨p,dec,_,run,_⟩,refusal⟩ := (claim target 10000000).checkGraph_refutes
    (interprets target _) ok valid
  exact ⟨by decide +kernel,⟨p,dec,run⟩,refusal⟩

end Checks.Primes
