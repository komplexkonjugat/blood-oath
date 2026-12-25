import LoopReplay

/- Share the actual relocated prefix including its proofs, down to
   the last private lemma that agrees. Each block boundary still checks
   its own dependency layout and exact remaining allowance. -/
open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def frozenBisect : Graph := oathGraph% "bisect"
def bisectTables : Tables := (Graph.statements frozenBisect,Graph.proofs frozenBisect)
def bisectBlocks := Graph.layout frozenBisect
theorem bisect221 : Through bisectTables 221 1697613 := samePrefix repeated221
theorem bisect235 : Through bisectTables 235 1689004 := afterSlot bisect221
theorem bisect242 : Through bisectTables 242 1678376 := afterSlot bisect235
theorem bisect244 : Through bisectTables 244 1663929 := afterSlot bisect242
elab "bisectTheorem% " slot:num : term => reifyTheorem bisectTables slot.getNat
def bisectSum : Term × Term := bisectTheorem% 244
theorem bisect245 : Through bisectTables 245 1637209 :=
  largeStep bisect244 using bisectSum at 1663928
theorem bisect246 : Through bisectTables 246 1635984 := afterSlot bisect245
theorem bisect253 : Through bisectTables 253 1627952 := afterSlot bisect246
theorem bisect259 : Through bisectTables 259 1623727 := afterSlot bisect253
def bisectDescent := graphSplit% "bisect" 259 after bisect259
theorem bisect260 : Through bisectTables 260 1588919 :=
  chunkedStep bisect259 using bisectDescent at 1623726
theorem bisect263 : Through bisectTables 263 1577933 := afterSlot bisect260
def bisectEntry : Term × Term := bisectTheorem% 263
theorem bisect264 : Through bisectTables 264 1563058 :=
  largeStep bisect263 using bisectEntry at 1577932
theorem bisect265 : Through bisectTables 265 1555633 := afterSlot bisect264

theorem bisect0 : ThroughBlocks bisectBlocks 0 2000000 := rfl
theorem bisect1 : ThroughBlocks bisectBlocks 1 1719877 := repeated1
theorem bisect2 : ThroughBlocks bisectBlocks 2 1719689 := repeated2
theorem bisect3 : ThroughBlocks bisectBlocks 3 1697613 := bisect221
theorem bisect4 : ThroughBlocks bisectBlocks 4 1678376 := bisect242
theorem bisect5 : ThroughBlocks bisectBlocks 5 1635984 := bisect246
theorem bisect6 : ThroughBlocks bisectBlocks 6 1627952 := bisect253
theorem bisect7 : ThroughBlocks bisectBlocks 7 1577933 := bisect263
theorem bisect8 : ThroughBlocks bisectBlocks 8 1555633 := bisect265

theorem bisect_graph_checked : checkGraph 2000000 frozenBisect = true := by
  have ok : Graph.admissible frozenBisect = true := by decide +kernel
  have run : remainingGraph .start bisectBlocks 2000000 = some 1555633 :=
    (advance bisect0 to bisect1) <| (advance bisect1 to bisect2) <|
    (advance bisect2 to bisect3) <| (advance bisect3 to bisect4) <|
    (advance bisect4 to bisect5) <| (advance bisect5 to bisect6) <|
    (advance bisect6 to bisect7) <| (advance bisect7 to bisect8) rfl
  unfold bisectBlocks at run
  rw [checkGraph,ok,run]
  rfl

#print axioms bisect_graph_checked
