import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Checks.Views
import Checks.WordCases

/- Each refusal is universal in the candidate proof. The small closed
   reductions fix the counterexample in the decoded BIR machine. The
   compiled differential suite checks the deliberately faulty proof
   tables separately, including their raw acceptance in both checkers. -/
open Oath Oath.BIR Checks
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "fixture% " name:str : term => do
  return Lean.toExpr (← faultBytes name.getString)

namespace Refusal

def doubleBIR : List Nat := fixture% "double"
def branchBIR := flipBranch (fixture% "midpoint_u32")
def squareBIR := squareBytes doubleBIR
def repeatedBIR : List Nat := fixture% "repeated"
def riseBIR : List Nat := fixture% "rise"
def fieldBIR : List Nat := fixture% "field"
def readBIR : List Nat := fixture% "views/read"
def callBIR : List Nat := fixture% "views/call"
def cellsBIR : List Nat := fixture% "owned/cells"
def nestBIR : List Nat := fixture% "owned/nest"

-- The overflowing sum lies outside the consumer domain. Its observed
-- trap alone cannot refute that claim. Instead, show that the missing
-- guard changes the required entry statement for *every* such graph.
theorem refuse_entry (diff : Frozen.entry real ≠ Frozen.entry bad)
    (fault : faultMatches bytes c g real bad = true) : c.validate bytes g = false := by
  unfold faultMatches at fault
  unfold Frozen.validate
  cases h : linkRun .frozen bytes with
  | none => rfl
  | some l =>
    obtain ⟨p,t⟩ := l
    rw [h] at fault
    simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq] at fault
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,wrong⟩ := fault
    apply Bool.eq_false_iff.mpr
    intro ok
    have right := (Bool.and_eq_true_iff.mp ok).2
    have a := (of_decide_eq_true (Bool.and_eq_true_iff.mp right).2).2.2.2.2.1
    have b := (of_decide_eq_true (Bool.and_eq_true_iff.mp wrong).2).2.2.2.2.1
    exact diff (Option.some.inj (a.symm.trans b))

def arithmeticLimit := 3
def stepLimit := 40
def callLimit := 32
def cellLimit := 21
def nestLimit := 60

def sample (bytes : List Nat) (m : Mode) (x y : Nat) (steps := stepLimit) :=
  (decode bytes).bind fun p => runSteps p m 0 steps (start p (inputs x y))

theorem observation {steps : Nat} (e : sample bytes m x y steps = some z) :
    ∃ p, decode bytes = some p ∧ Completes p m (inputs x y) z := by
  obtain ⟨p,h,r⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨p,h,completes (runSteps_sound r)⟩

theorem guard_refused :
    (∃ p, decode doubleBIR = some p ∧
      Completes p .frozen (inputs (2^62) 0) (.trap .overflow (some 0))) ∧
    ∀ g, faultMatches doubleBIR doubleClaim g (doubleRun true) (doubleRun false) = true →
      doubleClaim.validate doubleBIR g = false :=
  ⟨observation (steps := arithmeticLimit) (by decide +kernel),fun _ => refuse_entry (by decide +kernel)⟩

theorem branch_refused :
    (∃ p, decode branchBIR = some p ∧ Completes p .contract (inputs 0 1) .denied) ∧
    ∀ fuel m ps, checkModule fuel m ps = true →
      midpointContract.validate branchBIR m = false := by
  have seen := observation (bytes := branchBIR) (m := .contract) (x := 0) (y := 1)
    (z := .denied) (steps := stepLimit) (by decide +kernel)
  obtain ⟨p,h,fin⟩ := seen
  exact ⟨⟨p,h,fin⟩,fun _ _ _ => midpointContract.refuse_denied h fin.1⟩

private theorem square_interprets :
    squareClaim.Interprets (fun n => decide (n < 2^63)) (fun n => n*n) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.bound l.supported (n := n) (.refl _) .i64),
    (Conv.root .beta).trans (l.product (.refl _) (.refl _))⟩

private theorem zero_interprets :
    zeroClaim.Interprets (fun n => decide (n = 1)) (fun _ => 0) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.same (.refl _) (.refl _)),.root .beta⟩

private theorem rise_interprets :
    riseClaim.Interprets (fun n => decide (n < 2^63)) (fun n => 1+n) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.bound l.supported (n := n) (.refl _) .i64),
    (Conv.root .beta).trans (l.base.add (.refl _) (.refl _))⟩

private theorem field_interprets :
    fieldClaim.Interprets (fun n => decide (n < 2^63)) (fun _ => 1) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.bound l.supported (n := n) (.refl _) .i64),.root .beta⟩

def Disagrees (c : Frozen) (bytes : List Nat) (x : Nat) (o : Outcome) :=
  (∃ p, decode bytes = some p ∧ Completes p .frozen (inputs x 0) o) ∧
    ∀ fuel g, checkGraph fuel g = true → c.validate bytes g = false

theorem mismatch (spec : c.Interprets dom value) (inside : dom x = true)
    (wrong : o ≠ Outcome.normal (value x)) (steps : Nat)
    (e : sample bytes .frozen x 0 steps = some o) :
    Disagrees c bytes x o := by
  obtain ⟨p,h,fin⟩ := observation e
  exact ⟨⟨p,h,fin⟩,fun _ _ => c.refuse_mismatch spec h inside fin.1 wrong⟩

theorem mul_refused : Disagrees squareClaim squareBIR (2^32) (.trap .overflow (some 0)) :=
  mismatch square_interprets (by decide) (by decide) arithmeticLimit (by decide +kernel)

theorem back_refused : Disagrees zeroClaim repeatedBIR 1 (.normal 2) :=
  mismatch zero_interprets (by decide) (by decide) callLimit (by decide +kernel)

theorem rise_refused : Disagrees riseClaim riseBIR (2^63-1) (.trap .overflow (some 8)) :=
  mismatch rise_interprets (by decide) (by decide) callLimit (by decide +kernel)

theorem field_refused : Disagrees fieldClaim fieldBIR 5 (.normal 2) :=
  mismatch field_interprets (by decide) (by decide) callLimit (by decide +kernel)

-- A singleton domain makes every mutation falsifiable by one machine
-- run. Five faults share the same decoded array program.
theorem point_mismatch (steps : Nat) (wrong : o ≠ Outcome.normal answer)
    (e : sample bytes .frozen x 0 steps = some o) :
    Disagrees (pointClaim name x answer) bytes x o := by
  have spec : (pointClaim name x answer).Interprets (fun n => decide (n = x)) (fun _ => answer) := by
    intro D l n
    constructor
    · refine (Conv.root .beta).trans ?_
      simp only [Term.inst,Term.sub,sub_numeral,Term.push]
      exact l.base.same (.refl _) (.refl _)
    · refine (Conv.root .beta).trans ?_
      simp only [Term.inst,sub_numeral]
      exact .refl _
  exact mismatch spec (by simp) wrong steps e

theorem rem_refused : Disagrees (pointClaim "cells" 0 1) cellsBIR 0 (.trap .divisionByZero (some 8)) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem store_refused : Disagrees (pointClaim "cells" 4 0) cellsBIR 4 (.trap .bounds (some 4)) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem load_refused : Disagrees (pointClaim "cells" 2 0) cellsBIR 2 (.trap .bounds (some 13)) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem index_refused : Disagrees (pointClaim "cells" 1 1) cellsBIR 1 (.normal 0) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem stale_refused : Disagrees (pointClaim "cells" 3 0) cellsBIR 3 (.normal 1) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem nest_refused : Disagrees (pointClaim "nest" 1 0) nestBIR 1 (.normal 1) :=
  point_mismatch nestLimit (by decide) (by decide +kernel)

-- Factor at the decoder boundary. The kernel checks the actual typed
-- instructions, both symbolic answers and the refusal for *any* encoding.
-- The compiled test matches all eight linked envelopes to these programs;
-- WordReplay also closes those decoder equations under --full-artifacts.
open Checks.WordCases

def WordRefusal (c : Case) :=
  let x := inputs c.x 0
  Computation.recover c.program .frozen = some c.real ∧
  Completes c.program .frozen x c.actual ∧
  (c.real.check Frozen.representation).run x 0 = c.actual.observe ∧
  (c.bad.check Frozen.representation).run x 0 = .returned c.wrong ∧
  c.actual ≠ .normal c.wrong ∧
  (∀ bytes, decode bytes = some c.program → Disagrees c.claim bytes c.x c.actual) ∧
  (∀ bytes g, faultMatches bytes c.claim g c.real c.bad = true → c.claim.validate bytes g = false)

theorem word_refusal {c : Case}
    (run : runSteps c.program .frozen 0 c.steps (start c.program (inputs c.x 0)) = some c.actual)
    (recover : Computation.recover c.program .frozen = some c.real)
    (real : (c.real.check Frozen.representation).run (inputs c.x 0) 0 = c.actual.observe)
    (bad : (c.bad.check Frozen.representation).run (inputs c.x 0) 0 = .returned c.wrong)
    (wrong : c.actual ≠ .normal c.wrong) (diff : Frozen.entry c.real ≠ Frozen.entry c.bad) :
    WordRefusal c := by
  refine ⟨recover,completes (runSteps_sound run),real,bad,wrong,?_,fun _ _ => refuse_entry diff⟩
  intro bytes dec
  apply point_mismatch c.steps wrong
  rw [sample,dec,Option.bind_some]
  exact run

theorem width_refused : WordRefusal width := by apply word_refusal <;> decide +kernel
theorem mask_refused : WordRefusal mask := by apply word_refusal <;> decide +kernel
theorem arithmetic_refused : WordRefusal arithmetic := by apply word_refusal <;> decide +kernel
theorem checked_refused : WordRefusal checked := by apply word_refusal <;> decide +kernel
theorem inferred_refused : WordRefusal inferred := by apply word_refusal <;> decide +kernel
theorem andOr_refused : WordRefusal andOr := by apply word_refusal <;> decide +kernel
theorem neighbor_refused : WordRefusal neighbor := by apply word_refusal <;> decide +kernel
theorem proved_refused : WordRefusal proved := by apply word_refusal <;> decide +kernel

open Oath.BIR.Slice Checks.Views

def viewSample (bytes : List Nat) (xs : Inputs) :=
  (Slice.decode bytes).bind fun p => Slice.observe p (views xs) stepLimit (start p.main (scalars xs))

def Rejected (bytes : List Nat) (xs : Inputs) (o : Outcome) :=
  (∃ p, Slice.decode bytes = some p ∧ Slice.Completes p (views xs) (scalars xs) o) ∧
    ∀ r fuel g, checkGraph fuel g = true → claim.validate r bytes g = false

theorem mismatchView (ty : xs.map Arg.ty = claim.params) (inDomain : meaning.safe xs = true)
    (wrong : o ≠ Outcome.normal 1) (e : viewSample bytes xs = some o) :
    Rejected bytes xs o := by
  obtain ⟨p,h,run⟩ := Option.bind_eq_some_iff.mp e
  have fin := Slice.completes (Slice.observe_sound run)
  refine ⟨⟨p,h,fin⟩,fun _ _ _ => claim.refuse interprets h ty inDomain fin.1 ?_⟩
  intro n post
  have eq : n = 1 := post.2 rfl
  rw [eq]
  exact wrong

theorem read_refused : Rejected readBIR (marked []) (.trap .bounds (some 1)) :=
  mismatchView rfl (by decide) (by decide) (by decide +kernel)

theorem call_refused : Rejected callBIR (marked [0]) (.normal 0) :=
  mismatchView rfl (by decide) (by decide) (by decide +kernel)

theorem budget :
    let runs := [doubleBIR,branchBIR,squareBIR,repeatedBIR,riseBIR,fieldBIR,readBIR,callBIR]
    runs.length = 8 ∧ WordCases.all.length = 8 ∧
    2 * arithmeticLimit + 3 * stepLimit + 3 * callLimit + 5 * cellLimit + nestLimit +
      (WordCases.all.map Case.steps).sum ≤ 512 ∧
      ((cellsBIR :: nestBIR :: runs).map List.length).sum ≤ 8192 := by decide +kernel

end Refusal

#print axioms Refusal.refuse_entry
#print axioms Refusal.observation
#print axioms Refusal.mismatch
#print axioms Refusal.mismatchView
#print axioms Refusal.guard_refused
#print axioms Refusal.branch_refused
#print axioms Refusal.mul_refused
#print axioms Refusal.back_refused
#print axioms Refusal.rise_refused
#print axioms Refusal.field_refused
#print axioms Refusal.read_refused
#print axioms Refusal.call_refused
#print axioms Refusal.point_mismatch
#print axioms Refusal.rem_refused
#print axioms Refusal.store_refused
#print axioms Refusal.load_refused
#print axioms Refusal.index_refused
#print axioms Refusal.stale_refused
#print axioms Refusal.nest_refused
#print axioms Refusal.word_refusal
#print axioms Refusal.width_refused
#print axioms Refusal.mask_refused
#print axioms Refusal.arithmetic_refused
#print axioms Refusal.checked_refused
#print axioms Refusal.inferred_refused
#print axioms Refusal.andOr_refused
#print axioms Refusal.neighbor_refused
#print axioms Refusal.proved_refused
#print axioms Refusal.budget

open Lean in
run_cmd
  for thm in [``Refusal.refuse_entry, ``Refusal.observation, ``Refusal.mismatch,
              ``Refusal.mismatchView, ``Refusal.guard_refused, ``Refusal.branch_refused,
              ``Refusal.mul_refused, ``Refusal.back_refused, ``Refusal.rise_refused,
              ``Refusal.field_refused, ``Refusal.read_refused, ``Refusal.call_refused,
              ``Refusal.point_mismatch, ``Refusal.rem_refused, ``Refusal.store_refused,
              ``Refusal.load_refused, ``Refusal.index_refused, ``Refusal.stale_refused,
              ``Refusal.nest_refused, ``Refusal.word_refusal, ``Refusal.width_refused,
              ``Refusal.mask_refused, ``Refusal.arithmetic_refused, ``Refusal.checked_refused,
              ``Refusal.inferred_refused, ``Refusal.andOr_refused, ``Refusal.neighbor_refused,
              ``Refusal.proved_refused, ``Refusal.budget] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
