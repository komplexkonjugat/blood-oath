import CallReplay

/- The pair program shares the division bounds with bisect. In the
   comparison its remaining globals are relocated past the other proof,
   so replay that suffix at its actual addresses in each graph. -/
open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def frozenSplit : Graph := oathGraph% "split"
def splitTables : Tables := (Graph.statements frozenSplit,Graph.proofs frozenSplit)
def splitBlocks := Graph.layout frozenSplit
elab "splitTheorem% " slot:num : term => reifyTheorem splitTables slot.getNat

theorem split253 : Through splitTables 253 1627952 := bisect253
theorem split260 : Through splitTables 260 1625491 := afterSlot split253
def splitRebuild : Term × Term := splitTheorem% 260
theorem split261 : Through splitTables 261 1604795 :=
  largeStep split260 using splitRebuild at 1625490
theorem split262 : Through splitTables 262 1590167 := afterSlot split261
theorem split265 : Through splitTables 265 1575883 := afterSlot split262
def splitEntry : Term × Term := splitTheorem% 265
theorem split266 : Through splitTables 266 1552348 :=
  largeStep split265 using splitEntry at 1575882
theorem split267 : Through splitTables 267 1541539 := afterSlot split266

theorem split0 : ThroughBlocks splitBlocks 0 2000000 := rfl
theorem split1 : ThroughBlocks splitBlocks 1 1719877 := bisect1
theorem split2 : ThroughBlocks splitBlocks 2 1719689 := bisect2
theorem split3 : ThroughBlocks splitBlocks 3 1697613 := bisect3
theorem split4 : ThroughBlocks splitBlocks 4 1678376 := bisect4
theorem split5 : ThroughBlocks splitBlocks 5 1635984 := bisect5
theorem split6 : ThroughBlocks splitBlocks 6 1627952 := split253
theorem split7 : ThroughBlocks splitBlocks 7 1575883 := split265
theorem split8 : ThroughBlocks splitBlocks 8 1541539 := split267

theorem split_graph_checked : checkGraph 2000000 frozenSplit = true := by
  have ok : Graph.admissible frozenSplit = true := by decide +kernel
  have run : remainingGraph .start splitBlocks 2000000 = some 1541539 :=
    (advance split0 to split1) <| (advance split1 to split2) <|
    (advance split2 to split3) <| (advance split3 to split4) <|
    (advance split4 to split5) <| (advance split5 to split6) <|
    (advance split6 to split7) <| (advance split7 to split8) rfl
  unfold splitBlocks at run
  rw [checkGraph,ok,run]
  rfl

def recursivePair : Graph := oathGraph% "bisect-split"
def pairTables : Tables := (Graph.statements recursivePair,Graph.proofs recursivePair)
def pairBlocks := Graph.layout recursivePair
elab "pairTheorem% " slot:num : term => reifyTheorem pairTables slot.getNat

theorem pair265 : Through pairTables 265 1555633 := bisect265
theorem pair272 : Through pairTables 272 1553172 := afterSlot pair265
def pairRebuild : Term × Term := pairTheorem% 272
theorem pair273 : Through pairTables 273 1532476 :=
  largeStep pair272 using pairRebuild at 1553171
theorem pair274 : Through pairTables 274 1517848 := afterSlot pair273
theorem pair277 : Through pairTables 277 1503564 := afterSlot pair274
def pairEntry : Term × Term := pairTheorem% 277
theorem pair278 : Through pairTables 278 1480029 :=
  largeStep pair277 using pairEntry at 1503563
theorem pair279 : Through pairTables 279 1469220 := afterSlot pair278
def pairEquality := graphSplit% "bisect-split" 279 after pair279
theorem pair280 : Through pairTables 280 1460101 :=
  chunkedStep pair279 using pairEquality at 1469219

theorem pair0 : ThroughBlocks pairBlocks 0 2000000 := rfl
theorem pair1 : ThroughBlocks pairBlocks 1 1719877 := bisect1
theorem pair2 : ThroughBlocks pairBlocks 2 1719689 := bisect2
theorem pair3 : ThroughBlocks pairBlocks 3 1697613 := bisect3
theorem pair4 : ThroughBlocks pairBlocks 4 1678376 := bisect4
theorem pair5 : ThroughBlocks pairBlocks 5 1635984 := bisect5
theorem pair6 : ThroughBlocks pairBlocks 6 1627952 := bisect6
theorem pair7 : ThroughBlocks pairBlocks 7 1577933 := bisect7
theorem pair8 : ThroughBlocks pairBlocks 8 1555633 := pair265
theorem pair9 : ThroughBlocks pairBlocks 9 1503564 := pair277
theorem pair10 : ThroughBlocks pairBlocks 10 1469220 := pair279
theorem pair11 : ThroughBlocks pairBlocks 11 1460101 := pair280

theorem recursive_equiv_checked : checkGraph 2000000 recursivePair = true := by
  have ok : Graph.admissible recursivePair = true := by decide +kernel
  have run : remainingGraph .start pairBlocks 2000000 = some 1460101 :=
    (advance pair0 to pair1) <| (advance pair1 to pair2) <|
    (advance pair2 to pair3) <| (advance pair3 to pair4) <|
    (advance pair4 to pair5) <| (advance pair5 to pair6) <|
    (advance pair6 to pair7) <| (advance pair7 to pair8) <|
    (advance pair8 to pair9) <| (advance pair9 to pair10) <|
    (advance pair10 to pair11) rfl
  unfold pairBlocks at run
  rw [checkGraph,ok,run]
  rfl

#print axioms split_graph_checked
#print axioms recursive_equiv_checked
