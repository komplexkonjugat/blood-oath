import ViewAccess

open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "viewPrefix%" : term => do
  return Lean.toExpr (Checks.viewLibrary (← readGraph "views"))

def viewPrefix : Graph := viewPrefix%
def viewBlocks := Graph.layout viewPrefix
theorem views0 : ThroughBlocks viewBlocks 0 2000000 := rfl
theorem views1 : ThroughBlocks viewBlocks 1 1719877 := machine202
theorem views2 : ThroughBlocks viewBlocks 2 1697801 := countdown219
theorem views3 : ThroughBlocks viewBlocks 3 1076825 := view394
-- Bound each module separately, including the quadratic label check.
-- Keep the aggregate node count and the live frontier across all imports.
private theorem views_admissible : Graph.admissible viewPrefix = true := by
  unfold Graph.admissible
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · decide +kernel
  · decide +kernel
  · rw [show viewPrefix = [viewPrefix[0]!,viewPrefix[1]!,viewPrefix[2]!] from rfl]
    simp only [List.all_cons,Bool.and_eq_true,List.all_nil]
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem views_graph_checked : checkGraph 2000000 viewPrefix = true := by
  have run : remainingGraph .start viewBlocks 2000000 = some 1076825 :=
    (advance views0 to views1) <| (advance views1 to views2) <| (advance views2 to views3) rfl
  unfold viewBlocks at run
  rw [checkGraph,views_admissible,run]
  rfl

#print axioms views_graph_checked

open Lean in
run_cmd
  for ax in ← collectAxioms ``views_graph_checked do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "views_graph_checked depends on forbidden axiom {ax}"
