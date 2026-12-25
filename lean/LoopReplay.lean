import KernelReplay

/- Reuse the checked machine and specification only where the relocated
   declaration and witness streams coincide. The standalone contract has
   no specification segment, so its loop globals are two slots earlier. -/
open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def countdownTables : Tables := oathTables% "countdown"
theorem countdown202 : Through countdownTables 202 1719877 := machine202
theorem countdown212 : Through countdownTables 212 1714073 := afterSlot countdown202
theorem countdown218 : Through countdownTables 218 1707524 := afterSlot countdown212
theorem countdown219 : Through countdownTables 219 1697801 := afterSlot countdown218
def countdownEntry : Term × Term := oathTheorem% "countdown" 219
theorem countdown220 : Through countdownTables 220 1685023 :=
  largeStep countdown219 using countdownEntry at 1697800
theorem countdown221 : Through countdownTables 221 1681012 := afterSlot countdown220
theorem countdown_checked : checkModule 2000000 countdownTables.1 countdownTables.2 = true :=
  closeModule countdown221 (by decide +kernel)

def frozenRepeated : Graph := oathGraph% "repeated"
def repeatedTables : Tables := (Graph.statements frozenRepeated,Graph.proofs frozenRepeated)
def repeatedBlocks := Graph.layout frozenRepeated

elab "repeatedTheorem% " slot:num : term => reifyTheorem repeatedTables slot.getNat

theorem repeated202 : Through repeatedTables 202 1719877 := samePrefix machine202
theorem repeated204 : Through repeatedTables 204 1719689 := afterSlot repeated202
theorem repeated214 : Through repeatedTables 214 1713885 := afterSlot repeated204
theorem repeated220 : Through repeatedTables 220 1707336 := afterSlot repeated214
theorem repeated221 : Through repeatedTables 221 1697613 := afterSlot repeated220
theorem repeated223 : Through repeatedTables 223 1683166 := afterSlot repeated221
def repeatedSum : Term × Term := repeatedTheorem% 223
theorem repeated224 : Through repeatedTables 224 1656446 :=
  largeStep repeated223 using repeatedSum at 1683165
theorem repeated225 : Through repeatedTables 225 1655221 := afterSlot repeated224
theorem repeated232 : Through repeatedTables 232 1646472 := afterSlot repeated225
def repeatedProgress : Term × Term := repeatedTheorem% 232
theorem repeated233 : Through repeatedTables 233 1624598 :=
  largeStep repeated232 using repeatedProgress at 1646471
theorem repeated234 : Through repeatedTables 234 1621522 := afterSlot repeated233
theorem repeated235 : Through repeatedTables 235 1613402 := afterSlot repeated234
theorem repeated236 : Through repeatedTables 236 1597246 := afterSlot repeated235

theorem repeated0 : ThroughBlocks repeatedBlocks 0 2000000 := rfl
theorem repeated1 : ThroughBlocks repeatedBlocks 1 1719877 := repeated202
theorem repeated2 : ThroughBlocks repeatedBlocks 2 1719689 := repeated204
theorem repeated3 : ThroughBlocks repeatedBlocks 3 1697613 := repeated221
theorem repeated4 : ThroughBlocks repeatedBlocks 4 1655221 := repeated225
theorem repeated5 : ThroughBlocks repeatedBlocks 5 1621522 := repeated234
theorem repeated6 : ThroughBlocks repeatedBlocks 6 1597246 := repeated236

theorem repeated_graph_run : remainingGraph .start repeatedBlocks 2000000 = some 1597246 :=
  (advance repeated0 to repeated1) <| (advance repeated1 to repeated2) <|
  (advance repeated2 to repeated3) <| (advance repeated3 to repeated4) <|
  (advance repeated4 to repeated5) <| (advance repeated5 to repeated6) rfl

theorem repeated_graph_checked : checkGraph 2000000 frozenRepeated = true := by
  have ok : Graph.admissible frozenRepeated = true := by decide +kernel
  rw [checkGraph,ok,show remainingGraph .start (Graph.layout frozenRepeated) 2000000 =
    some 1597246 from repeated_graph_run]
  rfl

-- Only the last two blocks are new in the combined graph. In particular
-- the shared private bounds are charged once at their relocated slots.
def combined : Graph := oathGraph% "equiv"
def combinedTables : Tables := (Graph.statements combined,Graph.proofs combined)
def combinedBlocks := Graph.layout combined

theorem combined236 : Through combinedTables 236 1597246 := repeated236
theorem combined238 : Through combinedTables 238 1585954 := afterSlot combined236
theorem combined239 : Through combinedTables 239 1582379 := afterSlot combined238

theorem combined0 : ThroughBlocks combinedBlocks 0 2000000 := rfl
theorem combined1 : ThroughBlocks combinedBlocks 1 1719877 := repeated1
theorem combined2 : ThroughBlocks combinedBlocks 2 1719689 := repeated2
theorem combined3 : ThroughBlocks combinedBlocks 3 1697613 := repeated3
theorem combined4 : ThroughBlocks combinedBlocks 4 1655221 := repeated4
theorem combined5 : ThroughBlocks combinedBlocks 5 1621522 := repeated5
theorem combined6 : ThroughBlocks combinedBlocks 6 1597246 := combined236
theorem combined7 : ThroughBlocks combinedBlocks 7 1585954 := combined238
theorem combined8 : ThroughBlocks combinedBlocks 8 1582379 := combined239

theorem equiv_graph_run : remainingGraph .start combinedBlocks 2000000 = some 1582379 :=
  (advance combined0 to combined1) <| (advance combined1 to combined2) <|
  (advance combined2 to combined3) <| (advance combined3 to combined4) <|
  (advance combined4 to combined5) <| (advance combined5 to combined6) <|
  (advance combined6 to combined7) <| (advance combined7 to combined8) rfl

theorem equiv_graph_checked : checkGraph 2000000 combined = true := by
  have ok : Graph.admissible combined = true := by decide +kernel
  rw [checkGraph,ok,show remainingGraph .start (Graph.layout combined) 2000000 =
    some 1582379 from equiv_graph_run]
  rfl

#print axioms countdown_checked
#print axioms repeated_graph_run
#print axioms repeated_graph_checked
#print axioms equiv_graph_run
#print axioms equiv_graph_checked

open Lean in
run_cmd
  for thm in [``countdown_checked, ``repeated_graph_run, ``repeated_graph_checked,
              ``equiv_graph_run, ``equiv_graph_checked] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
