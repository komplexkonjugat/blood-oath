import KernelReplay
import Checks.Claims
import Checks.Translator

/- Reify the entire linked envelopes, including v31 framing and ownership
   metadata. The kernel itself decodes the octets, reconstructs the runs
   and compares both theorem statements and the pinned definitions. -/
open Oath Oath.BIR Checks

elab "oathBir% " file:str : term => do
  let some root ← IO.getEnv "OATH_PROOFS" | throwError "set OATH_PROOFS to the release proofs directory"
  let bytes ← Oath.Frame.readFile (System.FilePath.mk root / s!"{file.getString}.bir") 65536
  return Lean.toExpr (bytes.data.toList.map UInt8.toNat)

def remainingBIR : List Nat := oathBir% "remaining"
def midpointBIR : List Nat := oathBir% "midpoint_u32"
def doubleBIR : List Nat := oathBir% "double"

set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

theorem remaining_validated : remainingContract.validate remainingBIR remainingTables.1 = true :=
  by decide +kernel
theorem midpoint_validated : midpointContract.validate midpointBIR midpoint_u32.1 = true :=
  by decide +kernel
theorem double_validated : doubleClaim.validate doubleBIR frozenDouble = true :=
  by decide +kernel

theorem remaining_adequate :
    ∃ p, decode remainingBIR = some p ∧ remainingContract.Adequate p :=
  remainingContract.checkModule_adequate remaining_checked remaining_validated

theorem midpoint_adequate :
    ∃ p, decode midpointBIR = some p ∧ midpointContract.Adequate p :=
  midpointContract.checkModule_adequate midpoint_u32_checked midpoint_validated

theorem double_adequate :
    ∃ p, decode doubleBIR = some p ∧
      doubleClaim.Adequate (fun n => decide (n ≤ 1000000)) (fun n => 2*n) p :=
  doubleClaim.checkGraph_adequate double_interprets double_graph_checked double_validated

-- State the selected postconditions and actual machine outcomes without
-- leaving any validation, typing or execution premises for the caller.
theorem remaining_semantics :
    ∃ p, decode remainingBIR = some p ∧
      Completes p .contract (inputs 0 0) (.normal 60) ∧
      ∀ a b, a < 256 → b < 256 →
        (a+b ≤ 60 → Completes p .contract (inputs a b) (.normal (60-a-b))) ∧
        (60 < a+b ↔ Completes p .contract (inputs a b) .denied) := by
  obtain ⟨p,h,ok⟩ := remaining_adequate
  exact ⟨p,h,(remaining_value ok 0 0 (by decide) (by decide)).1 (by decide),remaining_value ok⟩

theorem midpoint_semantics :
    ∃ p, decode midpointBIR = some p ∧
      Completes p .contract (inputs 0 1) (.normal 0) ∧
      ∀ lo hi, lo < 2^32 → hi < 2^32 →
        (lo < hi → Completes p .contract (inputs lo hi) (.normal ((lo+hi)/2)) ∧
          Mean lo hi ((lo+hi)/2)) ∧
        (hi ≤ lo ↔ Completes p .contract (inputs lo hi) .denied) := by
  obtain ⟨p,h,ok⟩ := midpoint_adequate
  exact ⟨p,h,((midpoint_value ok 0 1 (by decide) (by decide)).1 (by decide)).1,midpoint_value ok⟩

theorem double_semantics :
    ∃ p, decode doubleBIR = some p ∧
      Completes p .frozen (inputs 5 0) (.normal 10) ∧
      ∀ n, n ≤ 1000000 → n < 2^63 ∧ Completes p .frozen (inputs n 0) (.normal (2*n)) := by
  obtain ⟨p,h,ok⟩ := double_adequate
  exact ⟨p,h,ok.admitted.2.2,fun n d => ok.point n (decide_eq_true d)⟩

/- Certify the corrupted translator controls too. The altered graph reuses
   the real library, specification, private lemmas, dependencies and labels.
   The test-only frame writer separately regenerates all digests for both
   raw CLIs. Only the arithmetic guard is absent from the two new goals. -/
elab "guardFaultTables%" : term => do return Lean.toExpr (← guardFaultTables)

def missingGuard := guardFault frozenDouble guardFaultTables%
private def badBlocks := Graph.layout missingGuard
private theorem bad0 : Segments.ThroughBlocks badBlocks 0 2000000 := rfl
private theorem bad1 : Segments.ThroughBlocks badBlocks 1 1719877 := double1
private theorem bad2 : Segments.ThroughBlocks badBlocks 2 1719689 := double2
private theorem bad3 : Segments.ThroughBlocks badBlocks 3 1677297 := double3

theorem guard_fault_checked : checkGraph 2000000 missingGuard = true := by
  have ok : Graph.admissible missingGuard = true := by decide +kernel
  have run : Segments.remainingGraph .start badBlocks 2000000 = some 1668257 :=
    Segments.afterBlock bad0 bad1 (by decide +kernel) (by decide +kernel) (by decide) (by decide) <|
    Segments.afterBlock bad1 bad2 (by decide +kernel) (by decide +kernel) (by decide) (by decide) <|
    Segments.afterBlock bad2 bad3 (by decide +kernel) (by decide +kernel) (by decide) (by decide) <|
    by decide +kernel
  unfold badBlocks at run
  rw [checkGraph,ok,run]
  rfl

theorem guard_fault_refused :
    let bad := Tree.returned (.add (.input 0) (.input 0))
    checkGraph 2000000 missingGuard = true ∧
    matchesRoots (Graph.statements missingGuard) (Frozen.entry (.scalar bad))
      (doubleClaim.live (.scalar bad)) = true ∧
    doubleClaim.validate doubleBIR missingGuard = false ∧
    (Frozen.represented bad).eval (inputs (2^62) 0) = .returned (2^63) ∧
    ∃ p, decode doubleBIR = some p ∧
      Completes p .frozen (inputs (2^62) 0) (.trap .overflow (some 0)) := by
  -- Outside the approved domain the missing guard still changes the
  -- meaning of the translated run, without falsifying the specification.
  have h : (decode doubleBIR).bind (fun p =>
      runSteps p .frozen 0 3 (start p (inputs (2^62) 0))) = some (.trap .overflow (some 0)) :=
    by decide +kernel
  obtain ⟨p,dec,run⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨guard_fault_checked,by decide +kernel,by decide +kernel,by decide +kernel,
    p,dec,completes (runSteps_sound run)⟩

-- Reversing the altered envelope's entry branch yields the original
-- well-typed goals. The actual machine denies the admission witness.
-- The final clause covers every reissued certificate and subject label.
theorem branch_fault_refused :
    checkModule 2000000 midpoint_u32.1 midpoint_u32.2 = true ∧
    midpointContract.validate (flipBranch midpointBIR) midpoint_u32.1 = false ∧
    (∃ p, decode (flipBranch midpointBIR) = some p ∧
      Completes p .contract (inputs 0 1) .denied) ∧
    ∀ fuel m ps, checkModule fuel m ps = true →
      midpointContract.validate (flipBranch midpointBIR) m = false := by
  have denied : (link .contract (flipBranch midpointBIR)).any
      (fun l => (l.tree.eval (inputs 0 1)).excluded) = true := by decide +kernel
  obtain ⟨p,t,h,r,v⟩ := linked denied
  have fin := denied_execution (c := none) r v
  exact ⟨midpoint_u32_checked,by decide +kernel,⟨p,h,fin⟩,
    fun _ _ _ ok => midpointContract.refuse_denied h fin.1 ok⟩

#print axioms remaining_validated
#print axioms midpoint_validated
#print axioms double_validated
#print axioms remaining_adequate
#print axioms midpoint_adequate
#print axioms double_adequate
#print axioms remaining_semantics
#print axioms midpoint_semantics
#print axioms double_semantics
#print axioms guard_fault_checked
#print axioms guard_fault_refused
#print axioms branch_fault_refused

open Lean in
run_cmd
  for thm in [``remaining_validated, ``midpoint_validated, ``double_validated,
              ``remaining_adequate, ``midpoint_adequate, ``double_adequate,
              ``remaining_semantics, ``midpoint_semantics, ``double_semantics,
              ``guard_fault_checked, ``guard_fault_refused, ``branch_fault_refused] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
