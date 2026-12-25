import LoopReplay
import ScalarReplay

/- Reduce the independent reader and statement comparisons on literal
   v31 octets. The final execution results have no checker premises. -/
open Oath Oath.BIR Checks
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def countdownBIR : List Nat := oathBir% "countdown"
def repeatedBIR : List Nat := oathBir% "repeated"

theorem countdown_validated : countdownContract.validate countdownBIR countdownTables.1 = true :=
  by decide +kernel
theorem repeated_validated : repeatedClaim.validate repeatedBIR frozenRepeated = true :=
  by decide +kernel
theorem equiv_validated : comparison.validate repeatedBIR doubleBIR combined = true :=
  by decide +kernel

theorem countdown_adequate :
    ∃ p, decode countdownBIR = some p ∧ countdownContract.Adequate p :=
  countdownContract.checkModule_adequate countdown_checked countdown_validated

theorem repeated_adequate :
    ∃ p, decode repeatedBIR = some p ∧
      repeatedClaim.Adequate (fun n => decide (n ≤ 1000000)) (fun n => 2*n) p :=
  repeatedClaim.checkGraph_adequate double_interprets repeated_graph_checked repeated_validated

theorem equiv_adequate :
    ∃ p q, decode repeatedBIR = some p ∧ decode doubleBIR = some q ∧
      comparison.Adequate p q (fun n => decide (n ≤ 1000000)) (fun n => 2*n) :=
  comparison.checkGraph_adequate double_interprets equiv_graph_checked equiv_validated

theorem countdown_semantics :
    ∃ p, decode countdownBIR = some p ∧
      Completes p .contract (inputs 1 0) (.normal 0) ∧
      ∀ n, n < 256 →
        (0 < n → Completes p .contract (inputs n 0) (.normal 0)) ∧
        (n = 0 ↔ Completes p .contract (inputs n 0) .denied) := by
  obtain ⟨p,h,ok⟩ := countdown_adequate
  have point (n : Nat) (hn : n < 256) :
      (0 < n → Completes p .contract (inputs n 0) (.normal 0)) ∧
      (n = 0 ↔ Completes p .contract (inputs n 0) .denied) := by
    obtain ⟨yes,no⟩ := ok.point n 0 ⟨hn,rfl⟩
    change (decide (0 < n) = false ↔ _) at no
    refine ⟨fun pos => ?_,by simpa using no⟩
    obtain ⟨v,fin,post⟩ := yes (decide_eq_true pos)
    have eq : v = 0 := of_decide_eq_true post
    rw [eq] at fin
    exact fin
  exact ⟨p,h,(point 1 (by decide)).1 (by decide),point⟩

theorem repeated_semantics :
    ∃ p, decode repeatedBIR = some p ∧
      Completes p .frozen (inputs 3 0) (.normal 6) ∧
      ∀ n, n ≤ 1000000 → n < 2^63 ∧ Completes p .frozen (inputs n 0) (.normal (2*n)) := by
  obtain ⟨p,h,ok⟩ := repeated_adequate
  exact ⟨p,h,ok.admitted.2.2,fun n d => ok.point n (decide_eq_true d)⟩

-- This uses only the combined certificate. Neither standalone graph
-- acceptance theorem is a premise of the semantic substitution proof.
theorem equiv_semantics :
    ∃ p q, decode repeatedBIR = some p ∧ decode doubleBIR = some q ∧
      Completes p .frozen (inputs 3 0) (.normal 6) ∧
      Completes q .frozen (inputs 5 0) (.normal 10) ∧
      ∀ n, n ≤ 1000000 → n < 2^63 ∧ ∃ r,
        Completes p .frozen (inputs n 0) (.normal r) ∧
        Completes q .frozen (inputs n 0) (.normal r) ∧ r = 2*n := by
  obtain ⟨p,q,a,b,ok⟩ := equiv_adequate
  exact ⟨p,q,a,b,ok.first.admitted.2.2,ok.second.admitted.2.2,
    fun n d => ok.substitute n (decide_eq_true d)⟩

#print axioms countdown_validated
#print axioms repeated_validated
#print axioms equiv_validated
#print axioms countdown_adequate
#print axioms repeated_adequate
#print axioms equiv_adequate
#print axioms countdown_semantics
#print axioms repeated_semantics
#print axioms equiv_semantics

open Lean in
run_cmd
  for thm in [``countdown_validated, ``repeated_validated, ``equiv_validated,
              ``countdown_adequate, ``repeated_adequate, ``equiv_adequate,
              ``countdown_semantics, ``repeated_semantics, ``equiv_semantics] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
