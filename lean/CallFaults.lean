import CallReplay
import Checks.Translator

/- The native tests regenerate both full v31 envelopes and both pairs
   of local tables. The faulty translator changes only a continuation.
   The independent transition system still sees the original program. -/
open Oath Oath.Segments Oath.BIR Checks Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "callFault% " name:str : term => do
  return Lean.toExpr (← faultGraph frozenBisect name.getString)
elab "callBytes% " name:str : term => do
  return Lean.toExpr (← faultBytes name.getString)

def riseBIR : List Nat := callBytes% "rise"
def fieldBIR : List Nat := callBytes% "field"
def missingAdd : Graph := callFault% "rise"
def wrongField : Graph := callFault% "field"

private def riseTables : Tables := (Graph.statements missingAdd,Graph.proofs missingAdd)
private def riseBlocks := Graph.layout missingAdd
private theorem rise202 : Through riseTables 202 1719877 := samePrefix machine202
private theorem rise204 : Through riseTables 204 1719821 := afterSlot rise202
private theorem rise214 : Through riseTables 214 1714017 := afterSlot rise204
private theorem rise220 : Through riseTables 220 1707468 := afterSlot rise214
private theorem rise221 : Through riseTables 221 1697745 := afterSlot rise220
private theorem rise235 : Through riseTables 235 1689136 := afterSlot rise221
private theorem rise242 : Through riseTables 242 1678508 := afterSlot rise235
elab "riseSplit% " slot:num " after " prior:ident : term => do
  splitTheorem riseTables slot.getNat (← Lean.Elab.Term.elabTerm prior none)
private def riseEntry := riseSplit% 242 after rise242
private theorem rise243 : Through riseTables 243 1659416 :=
  chunkedStep rise242 using riseEntry at 1678507
private def riseLive := riseSplit% 243 after rise243
private theorem rise244 : Through riseTables 244 1648284 :=
  chunkedStep rise243 using riseLive at 1659415
private theorem rise0 : ThroughBlocks riseBlocks 0 2000000 := rfl
private theorem rise1 : ThroughBlocks riseBlocks 1 1719877 := rise202
private theorem rise2 : ThroughBlocks riseBlocks 2 1719821 := rise204
private theorem rise3 : ThroughBlocks riseBlocks 3 1697745 := rise221
private theorem rise4 : ThroughBlocks riseBlocks 4 1678508 := rise242
private theorem rise5 : ThroughBlocks riseBlocks 5 1648284 := rise244

theorem rise_fault_checked : checkGraph 2000000 missingAdd = true := by
  have ok : Graph.admissible missingAdd = true := by decide +kernel
  have run : remainingGraph .start riseBlocks 2000000 = some 1648284 :=
    (advance rise0 to rise1) <| (advance rise1 to rise2) <| (advance rise2 to rise3) <|
    (advance rise3 to rise4) <| (advance rise4 to rise5) rfl
  unfold riseBlocks at run
  rw [checkGraph,ok,run]
  rfl

private def fieldTables : Tables := (Graph.statements wrongField,Graph.proofs wrongField)
private def fieldBlocks := Graph.layout wrongField
private theorem field202 : Through fieldTables 202 1719877 := rise202
private theorem field204 : Through fieldTables 204 1719834 := afterSlot field202
private theorem field214 : Through fieldTables 214 1714030 := afterSlot field204
private theorem field220 : Through fieldTables 220 1707481 := afterSlot field214
private theorem field221 : Through fieldTables 221 1697758 := afterSlot field220
private theorem field235 : Through fieldTables 235 1689149 := afterSlot field221
private theorem field242 : Through fieldTables 242 1678521 := afterSlot field235
elab "fieldSplit% " slot:num " after " prior:ident : term => do
  splitTheorem fieldTables slot.getNat (← Lean.Elab.Term.elabTerm prior none)
private def fieldEntry := fieldSplit% 242 after field242
private theorem field243 : Through fieldTables 243 1641599 :=
  chunkedStep field242 using fieldEntry at 1678520
private def fieldLive := fieldSplit% 243 after field243
private theorem field244 : Through fieldTables 244 1626443 :=
  chunkedStep field243 using fieldLive at 1641598
private theorem field0 : ThroughBlocks fieldBlocks 0 2000000 := rfl
private theorem field1 : ThroughBlocks fieldBlocks 1 1719877 := field202
private theorem field2 : ThroughBlocks fieldBlocks 2 1719834 := field204
private theorem field3 : ThroughBlocks fieldBlocks 3 1697758 := field221
private theorem field4 : ThroughBlocks fieldBlocks 4 1678521 := field242
private theorem field5 : ThroughBlocks fieldBlocks 5 1626443 := field244

theorem field_fault_checked : checkGraph 2000000 wrongField = true := by
  have ok : Graph.admissible wrongField = true := by decide +kernel
  have run : remainingGraph .start fieldBlocks 2000000 = some 1626443 :=
    (advance field0 to field1) <| (advance field1 to field2) <| (advance field2 to field3) <|
    (advance field3 to field4) <| (advance field4 to field5) rfl
  unfold fieldBlocks at run
  rw [checkGraph,ok,run]
  rfl

private theorem rise_interprets :
    riseClaim.Interprets (fun n => decide (n < 2^63)) (fun n => 1+n) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.bound l.supported (n := n) (.refl _) .i64),
    (Conv.root .beta).trans (l.base.add (.refl _) (.refl _))⟩

private theorem field_interprets :
    fieldClaim.Interprets (fun n => decide (n < 2^63)) (fun _ => 1) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.bound l.supported (n := n) (.refl _) .i64),.root .beta⟩

theorem rise_fault_refused :
    checkGraph 2000000 missingAdd = true ∧
    faultMatches riseBIR riseClaim missingAdd (riseRun true) (riseRun false) = true ∧
    riseClaim.validate riseBIR missingAdd = false ∧
    ((riseRun false).check Frozen.representation).run (inputs (2^63-1) 0) 2 = .returned (2^63) ∧
    (∃ p, decode riseBIR = some p ∧
      Completes p .frozen (inputs (2^63-1) 0) (.trap .overflow (some 8))) ∧
    ∀ gas g, checkGraph gas g = true → riseClaim.validate riseBIR g = false := by
  have exec : (decode riseBIR).bind (fun p =>
      runSteps p .frozen 0 64 (start p (inputs (2^63-1) 0))) = some (.trap .overflow (some 8)) :=
    by decide +kernel
  obtain ⟨p,h,r⟩ := Option.bind_eq_some_iff.mp exec
  have fin := completes (runSteps_sound r)
  exact ⟨rise_fault_checked,by decide +kernel,by decide +kernel,by decide +kernel,⟨p,h,fin⟩,
    fun _ _ => riseClaim.refuse_mismatch rise_interprets h (x := 2^63-1)
      (by decide) fin.1 (by decide)⟩

theorem field_fault_refused :
    checkGraph 2000000 wrongField = true ∧
    faultMatches fieldBIR fieldClaim wrongField (fieldRun true) (fieldRun false) = true ∧
    fieldClaim.validate fieldBIR wrongField = false ∧
    ((fieldRun false).check Frozen.representation).run (inputs 5 0) 2 = .returned 1 ∧
    (∃ p, decode fieldBIR = some p ∧ Completes p .frozen (inputs 5 0) (.normal 2)) ∧
    ∀ gas g, checkGraph gas g = true → fieldClaim.validate fieldBIR g = false := by
  have exec : (decode fieldBIR).bind (fun p =>
      runSteps p .frozen 0 64 (start p (inputs 5 0))) = some (.normal 2) := by decide +kernel
  obtain ⟨p,h,r⟩ := Option.bind_eq_some_iff.mp exec
  have fin := completes (runSteps_sound r)
  exact ⟨field_fault_checked,by decide +kernel,by decide +kernel,by decide +kernel,⟨p,h,fin⟩,
    fun _ _ => fieldClaim.refuse_mismatch field_interprets h (x := 5)
      (by decide) fin.1 (by decide)⟩

#print axioms rise_fault_checked
#print axioms rise_fault_refused
#print axioms field_fault_checked
#print axioms field_fault_refused

open Lean in
run_cmd
  for thm in [``rise_fault_checked, ``rise_fault_refused, ``field_fault_checked, ``field_fault_refused] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
