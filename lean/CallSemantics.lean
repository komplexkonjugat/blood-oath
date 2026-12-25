import CallContract
import PairReplay
import Checks.Claims
import LinkReplay

/- Bind all four certificates to literal linked envelopes. The combined
   theorem uses both roles and the equality in the combined graph alone. -/
open Oath Oath.BIR Checks Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def recedeBIR : List Nat := oathBir% "recede"
def bisectBIR : List Nat := oathBir% "bisect"
def splitBIR : List Nat := oathBir% "split"

elab "bisectRun%" : term => reifyLink bisectBIR
elab "splitRun%" : term => reifyLink splitBIR
def bisectRun : Reconstruction := bisectRun%
def splitRun : Reconstruction := splitRun%
theorem bisect_link : Linked bisectBIR bisectRun := by decide +kernel
theorem split_link : Linked splitBIR splitRun := by decide +kernel

theorem recede_validated : recedeContract.validate recedeBIR recedeTables.1 = true :=
  by decide +kernel
theorem bisect_validated : bisectClaim.validate bisectBIR frozenBisect = true :=
  by unfold Frozen.validate; rw [show linkRun .frozen bisectBIR = _ from bisect_link]; decide +kernel
theorem split_validated : splitClaim.validate splitBIR frozenSplit = true :=
  by unfold Frozen.validate; rw [show linkRun .frozen splitBIR = _ from split_link]; decide +kernel
theorem recursive_equiv_validated :
    recursiveComparison.validate bisectBIR splitBIR recursivePair = true :=
  validatePair (i := 7) (j := 9) bisect_link split_link
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem recede_semantics :
    ∃ p, decode recedeBIR = some p ∧
      Completes p .contract (inputs 1 0) (.normal 1) ∧
      ∀ n, n < 256 →
        (0 < n → Completes p .contract (inputs n 0) (.normal 1)) ∧
        (n = 0 ↔ Completes p .contract (inputs n 0) .denied) := by
  obtain ⟨p,h,ok⟩ := recedeContract.checkModule_adequate recede_checked recede_validated
  have point (n : Nat) (hn : n < 256) :
      (0 < n → Completes p .contract (inputs n 0) (.normal 1)) ∧
      (n = 0 ↔ Completes p .contract (inputs n 0) .denied) := by
    obtain ⟨yes,no⟩ := ok.point n 0 ⟨hn,rfl⟩
    change (decide (0 < n) = false ↔ _) at no
    refine ⟨fun pos => ?_,by simpa using no⟩
    obtain ⟨v,fin,post⟩ := yes (decide_eq_true pos)
    have eq : v = 1 := of_decide_eq_true post
    rw [eq] at fin
    exact fin
  exact ⟨p,h,(point 1 (by decide)).1 (by decide),point⟩

theorem bisect_semantics :
    ∃ p, decode bisectBIR = some p ∧
      Completes p .frozen (inputs 5 0) (.normal 10) ∧
      ∀ n, n ≤ 1000000 → n < 2^63 ∧ Completes p .frozen (inputs n 0) (.normal (2*n)) := by
  obtain ⟨p,h,ok⟩ := bisectClaim.checkGraph_adequate double_interprets
    bisect_graph_checked bisect_validated
  exact ⟨p,h,ok.admitted.2.2,fun n d => ok.point n (decide_eq_true d)⟩

theorem split_semantics :
    ∃ p, decode splitBIR = some p ∧
      Completes p .frozen (inputs 5 0) (.normal 10) ∧
      ∀ n, n ≤ 1000000 → n < 2^63 ∧ Completes p .frozen (inputs n 0) (.normal (2*n)) := by
  obtain ⟨p,h,ok⟩ := splitClaim.checkGraph_adequate double_interprets
    split_graph_checked split_validated
  exact ⟨p,h,ok.admitted.2.2,fun n d => ok.point n (decide_eq_true d)⟩

theorem recursive_equiv_semantics :
    ∃ p q, decode bisectBIR = some p ∧ decode splitBIR = some q ∧
      Completes p .frozen (inputs 5 0) (.normal 10) ∧
      Completes q .frozen (inputs 5 0) (.normal 10) ∧
      ∀ n, n ≤ 1000000 → n < 2^63 ∧ ∃ r,
        Completes p .frozen (inputs n 0) (.normal r) ∧
        Completes q .frozen (inputs n 0) (.normal r) ∧ r = 2*n := by
  obtain ⟨p,q,a,b,ok⟩ := recursiveComparison.checkGraph_adequate double_interprets
    recursive_equiv_checked recursive_equiv_validated
  exact ⟨p,q,a,b,ok.first.admitted.2.2,ok.second.admitted.2.2,
    fun n d => ok.substitute n (decide_eq_true d)⟩

#print axioms recede_validated
#print axioms bisect_validated
#print axioms split_validated
#print axioms recursive_equiv_validated
#print axioms recede_semantics
#print axioms bisect_semantics
#print axioms split_semantics
#print axioms recursive_equiv_semantics

open Lean in
run_cmd
  for thm in [``recede_checked, ``bisect_graph_checked, ``split_graph_checked,
              ``recursive_equiv_checked, ``recede_validated, ``bisect_validated,
              ``split_validated, ``recursive_equiv_validated, ``recede_semantics,
              ``bisect_semantics, ``split_semantics, ``recursive_equiv_semantics] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
