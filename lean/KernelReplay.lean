import Oath
import Oath.GraphFrame
import Lean

/- Reify the decoded tables as Lean data. Reading the bytes and
   identifying the file are external steps. The actual acceptance proof
   is by kernel reduction on those literals, independent of the CLI. -/
open Oath
deriving instance Lean.ToExpr for Oath.Prim
deriving instance Lean.ToExpr for Oath.Term
deriving instance Lean.ToExpr for Oath.Node
deriving instance Lean.ToExpr for Oath.Declaration
deriving instance Lean.ToExpr for Oath.Segment

abbrev Tables := Oath.Module × List Terms

private def readTables (name : String) : Lean.Elab.Term.TermElabM Tables := do
  let some root ← IO.getEnv "OATH_PROOFS" | throwError "set OATH_PROOFS to the release proofs directory"
  let s ← Frame.readFile (System.FilePath.mk root / s!"{name}.ocs")
  let p ← Frame.readFile (System.FilePath.mk root / s!"{name}.ocp")
  let .ok data := Frame.decode s p | throwError "invalid {name} frames"
  return data

elab "oathTables% " file:str : term => do
  return Lean.toExpr (← readTables file.getString)

elab "oathGraph% " file:str : term => do
  let some root ← IO.getEnv "OATH_PROOFS" | throwError "set OATH_PROOFS to the release proofs directory"
  let name := file.getString
  let (s,p) ← Frame.graphFiles (System.FilePath.mk root / s!"{name}.ogs")
    (System.FilePath.mk root / s!"{name}.ogp")
  let .ok g := Frame.decodeGraph s p | throwError "invalid {name} graph"
  return Lean.toExpr g

def paths : Oath.Module × List Terms := oathTables% "paths"
def flags : Oath.Module × List Terms := oathTables% "flags"

example : paths.1.map Oath.Declaration.name =
    ["Based", "point", "contraction", "apd", "pair_path"] := by decide

example : flags.1.map Oath.Declaration.name =
    ["count_true", "prepend_true", "skip_false", "two_flags"] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem paths_checked : checkModule 100000 paths.1 paths.2 = true := by decide +kernel

theorem paths_derivable : ModuleDerivable paths.1 paths.2 :=
  checkModule_sound _ _ _ paths_checked

set_option maxHeartbeats 3000000 in
theorem flags_checked : checkModule 10000 flags.1 flags.2 = true := by decide +kernel

theorem flags_derivable : ModuleDerivable flags.1 flags.2 :=
  checkModule_sound _ _ _ flags_checked

-- Replace the concrete count proof by the unapplied `prepend_true`.
set_option maxHeartbeats 3000000 in
theorem flags_bad_reference :
    checkModule 10000 flags.1 (flags.2.dropLast ++ [[.glob 1]]) = false := by decide +kernel

/- Use one kernel reduction per segment. Each number below is a claim
   about the remaining fuel; changing it invalidates the proof. Shared
   prefixes have to agree by definitional equality, including every proof
   body. Resource settings here are for Lean's own kernel. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false
open Oath.Segments

def halves : Tables := oathTables% "halves"
def unsigned : Tables := oathTables% "unsigned"
def execution : Tables := oathTables% "execution"
def bridge : Tables := oathTables% "bridge"
def midpoint : Tables := oathTables% "midpoint"
def midpoint_u32 : Tables := oathTables% "midpoint_u32"
def remainingTables : Tables := oathTables% "remaining"
def iteration : Tables := oathTables% "iteration"
def scan : Tables := oathTables% "first"

def witnesses (d : Tables) (n : Nat) := ((d.1.take n).filter (·.definition.isNone)).length

-- Avoid retaining the expansions of large shared tables throughout
-- kernel reduction of `declare`. Reification is just a hint: theoremStep
-- checks BOTH expansions against the original tables, including the proof.
private def reifyTheorem (d : Tables) (i : Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let some decl := d.1[i]? | throwError "no declaration at {i}"
  let some proof := d.2[witnesses d i]? | throwError "no witness for {i}"
  let some A := table i decl.statement | throwError "invalid statement at {i}"
  let some t := table i proof | throwError "invalid proof at {i}"
  -- Bound the tree walk before ToExpr, even for an exponential input DAG.
  let mut todo := [A,t]
  for _ in [:8192] do
    let node::rest := todo | break
    todo := match node with
      | .pi x y | .lam x y | .app x y => x::y::rest
      | _ => rest
  unless todo.isEmpty do throwError "oversized theorem reification at {i}"
  return Lean.toExpr (A,t)

elab "oathTheorem% " file:str slot:num : term => do
  reifyTheorem (← readTables file.getString) slot.getNat

abbrev Through (d : Tables) (n gas : Nat) :=
  remaining .start (d.1.take n) (d.2.take (witnesses d n)) 2000000 = some gas

theorem nextStep {d : Tables} {i j gas left : Nat}
    (h : Through d i gas) (a : i ≤ j) (b : witnesses d i ≤ witnesses d j)
    (r : remaining (validBindings h) ((d.1.drop i).take (j-i))
      ((d.2.drop (witnesses d i)).take (witnesses d j - witnesses d i)) gas = some left) :
    Through d j left := by
  have c := chainBindings h r
  rw [← List.take_add, ← List.take_add, Nat.add_sub_of_le a, Nat.add_sub_of_le b] at c
  exact c

local macro "afterSlot " h:ident : term =>
  `(nextStep $h (by decide) (by decide) (by decide +kernel))

-- For large tables use a shared stack, then release the expansion before
-- checking the declaration. Each `decide +kernel` makes a separate lemma.
local macro "largeStep " h:ident " using " terms:ident " at " gas:num : term =>
  `(nextStep $h (by decide) (by decide)
      (theoremStep _ (A := ($terms).1) (t := ($terms).2) (f := $gas)
        (by decide +kernel)
        (by rw [table_stack]; decide +kernel)
        (by rw [table_stack]; decide +kernel)
        (by decide +kernel)))

theorem slot6 : Through midpoint 6 1994183 := by decide +kernel
theorem slot13 : Through midpoint 13 1993150 := afterSlot slot6
theorem slot21 : Through midpoint 21 1987693 := afterSlot slot13
theorem slot27 : Through midpoint 27 1985704 := afterSlot slot21
theorem slot31 : Through midpoint 31 1976055 := afterSlot slot27
theorem slot45 : Through midpoint 45 1965110 := afterSlot slot31
theorem slot49 : Through midpoint 49 1960529 := afterSlot slot45
theorem slot50 : Through midpoint 50 1957144 := afterSlot slot49
theorem slot55 : Through midpoint 55 1949355 := afterSlot slot50
theorem slot65 : Through midpoint 65 1941546 := afterSlot slot55
theorem slot69 : Through midpoint 69 1934281 := afterSlot slot65
theorem slot72 : Through midpoint 72 1924907 := afterSlot slot69
theorem slot80 : Through midpoint 80 1916927 := afterSlot slot72
theorem slot81 : Through midpoint 81 1900177 := afterSlot slot80
theorem slot82 : Through midpoint 82 1881624 := afterSlot slot81
theorem slot105 : Through midpoint 105 1872673 := afterSlot slot82
theorem slot113 : Through midpoint 113 1867515 := afterSlot slot105
theorem slot121 : Through midpoint 121 1860510 := afterSlot slot113
theorem slot125 : Through midpoint 125 1852963 := afterSlot slot121
def allWidths : Term × Term := oathTheorem% "midpoint" 125
theorem slot126 : Through midpoint 126 1845117 := largeStep slot125 using allWidths at 1852962
theorem slot128 : Through midpoint 128 1840284 := afterSlot slot126

-- Only the concrete entry and admission witness differ at the other width.
theorem common32 : Through midpoint_u32 126 1845117 := slot126
theorem wide128 : Through midpoint_u32 128 1837164 := afterSlot common32

theorem remaining125 : Through remainingTables 125 1852963 := slot125
def remainingEntry : Term × Term := oathTheorem% "remaining" 125
def remainingLive : Term × Term := oathTheorem% "remaining" 126
theorem remaining126 : Through remainingTables 126 1820006 :=
  largeStep remaining125 using remainingEntry at 1852962
theorem remaining127 : Through remainingTables 127 1784292 :=
  largeStep remaining126 using remainingLive at 1820005

theorem order45 : Through halves 45 1965110 := slot45
theorem halves50 : Through halves 50 1957321 := afterSlot order45
theorem run105 : Through execution 105 1872673 := slot105
theorem execution114 : Through execution 114 1865746 := afterSlot run105

-- The scan adds a finite iteration rule to the same arithmetic base.
theorem scan125 : Through scan 125 1852963 := slot125
theorem scan140 : Through scan 140 1845137 := afterSlot scan125
theorem scan142 : Through scan 142 1836323 := afterSlot scan140
theorem scan146 : Through scan 146 1830689 := afterSlot scan142
theorem scan147 : Through scan 147 1830200 := afterSlot scan146
def scanProgress : Term × Term := oathTheorem% "first" 147
theorem scan148 : Through scan 148 1821786 := largeStep scan147 using scanProgress at 1830199
theorem scan150 : Through scan 150 1819194 := afterSlot scan148

theorem halves_checked : checkModule 2000000 halves.1 halves.2 = true :=
  closeModule halves50 (by decide +kernel)
theorem unsigned_checked : checkModule 2000000 unsigned.1 unsigned.2 = true :=
  closeModule slot82 (by decide +kernel)
theorem execution_checked : checkModule 2000000 execution.1 execution.2 = true :=
  closeModule execution114 (by decide +kernel)
theorem bridge_checked : checkModule 2000000 bridge.1 bridge.2 = true :=
  closeModule slot125 (by decide +kernel)
theorem midpoint_checked : checkModule 2000000 midpoint.1 midpoint.2 = true :=
  closeModule slot128 (by decide +kernel)
theorem midpoint_u32_checked : checkModule 2000000 midpoint_u32.1 midpoint_u32.2 = true :=
  closeModule wide128 (by decide +kernel)
theorem remaining_checked : checkModule 2000000 remainingTables.1 remainingTables.2 = true :=
  closeModule remaining127 (by decide +kernel)
theorem iteration_checked : checkModule 2000000 iteration.1 iteration.2 = true :=
  closeModule scan146 (by decide +kernel)
theorem scan_checked : checkModule 2000000 scan.1 scan.2 = true :=
  closeModule scan150 (by decide +kernel)

theorem halves_derivable : ModuleDerivable halves.1 halves.2 :=
  checkModule_sound _ _ _ halves_checked
theorem unsigned_derivable : ModuleDerivable unsigned.1 unsigned.2 :=
  checkModule_sound _ _ _ unsigned_checked
theorem execution_derivable : ModuleDerivable execution.1 execution.2 :=
  checkModule_sound _ _ _ execution_checked
theorem bridge_derivable : ModuleDerivable bridge.1 bridge.2 :=
  checkModule_sound _ _ _ bridge_checked
theorem midpoint_derivable : ModuleDerivable midpoint.1 midpoint.2 :=
  checkModule_sound _ _ _ midpoint_checked
theorem midpoint_u32_derivable : ModuleDerivable midpoint_u32.1 midpoint_u32.2 :=
  checkModule_sound _ _ _ midpoint_u32_checked
theorem remaining_derivable : ModuleDerivable remainingTables.1 remainingTables.2 :=
  checkModule_sound _ _ _ remaining_checked
theorem iteration_derivable : ModuleDerivable iteration.1 iteration.2 :=
  checkModule_sound _ _ _ iteration_checked
theorem scan_derivable : ModuleDerivable scan.1 scan.2 :=
  checkModule_sound _ _ _ scan_checked

-- Reify the six actual modules, including independently numbered
-- capacity and halves. Every relocated prefix has to coincide with the
-- previously checked literals and evidence at that exact fuel boundary.
def unsignedGraph : Graph := oathGraph% "unsigned"
def blocks := Graph.layout unsignedGraph
theorem unsigned_edges : unsignedGraph.map Segment.deps = [[],[],[0,1],[2],[2],[3,4]] :=
  by decide +kernel

theorem block0 : ThroughBlocks blocks 0 2000000 := rfl
theorem block1 : ThroughBlocks blocks 1 1994183 := slot6
theorem block2 : ThroughBlocks blocks 2 1987693 := slot21
theorem block3 : ThroughBlocks blocks 3 1965110 := slot45
theorem block4 : ThroughBlocks blocks 4 1957144 := slot50
theorem block5 : ThroughBlocks blocks 5 1949355 := slot55
theorem block6 : ThroughBlocks blocks 6 1881624 := slot82

local macro "advance " h:ident " to " g:ident : term =>
  `(afterBlock $h $g (by decide +kernel) (by decide +kernel) (by decide) (by decide))

theorem unsigned_graph_run : remainingGraph .start blocks 2000000 = some 1881624 :=
  (advance block0 to block1) <| (advance block1 to block2) <| (advance block2 to block3) <|
    (advance block3 to block4) <| (advance block4 to block5) <| (advance block5 to block6) rfl

theorem unsigned_graph_checked : checkGraph 2000000 unsignedGraph = true := by
  have ok : Graph.admissible unsignedGraph = true := by decide +kernel
  have run := unsigned_graph_run
  unfold blocks at run
  rw [checkGraph,ok,run]
  rfl

theorem unsigned_graph_derivable : GraphDerivable unsignedGraph :=
  checkGraph_sound _ _ unsigned_graph_checked

-- The first imported addition proof is replaced by a bare numeral.
-- Verification of this changed syntax must fail after framing succeeds.
def unsignedForged := unsignedGraph.set 0
  {unsignedGraph[0]! with proofs := [Node.con .zero] :: unsignedGraph[0]!.proofs.tail}

theorem unsigned_graph_refused :
    Graph.admissible unsignedForged = true ∧ checkGraph 2000000 unsignedForged = false :=
  by decide +kernel

-- The linked frozen example includes the entire machine library, the
-- specification, the private bounds and both consumer-selected roots.
-- Reuse the bridge only after comparing its first 125 relocated declarations
-- and proofs. These are reductions on the actual graph, including the two
-- image-dependent labels; the source binding is checked separately in Blood.
def frozenDouble : Graph := oathGraph% "double"
def frozenTables : Tables := (Graph.statements frozenDouble, Graph.proofs frozenDouble)
def frozenBlocks := Graph.layout frozenDouble

elab "frozenTheorem% " slot:num : term => reifyTheorem frozenTables slot.getNat

theorem double125 : Through frozenTables 125 1852963 := slot125
theorem double136 : Through frozenTables 136 1841735 := afterSlot double125
theorem double140 : Through frozenTables 140 1832085 := afterSlot double136
theorem double146 : Through frozenTables 146 1820786 := afterSlot double140
theorem double155 : Through frozenTables 155 1809934 := afterSlot double146
theorem double165 : Through frozenTables 165 1800816 := afterSlot double155
theorem double179 : Through frozenTables 179 1787004 := afterSlot double165
theorem double181 : Through frozenTables 181 1786754 := afterSlot double179
def divmodEq : Term × Term := frozenTheorem% 181
theorem double182 : Through frozenTables 182 1760736 := largeStep double181 using divmodEq at 1786753
theorem double183 : Through frozenTables 183 1756014 := afterSlot double182
def divmodUnique : Term × Term := frozenTheorem% 183
theorem double184 : Through frozenTables 184 1741016 := largeStep double183 using divmodUnique at 1756013
theorem double186 : Through frozenTables 186 1739165 := afterSlot double184
theorem double194 : Through frozenTables 194 1726834 := afterSlot double186
theorem double202 : Through frozenTables 202 1719877 := afterSlot double194
theorem double204 : Through frozenTables 204 1719689 := afterSlot double202
theorem double206 : Through frozenTables 206 1705242 := afterSlot double204
def sumOk : Term × Term := frozenTheorem% 206
theorem double207 : Through frozenTables 207 1678522 := largeStep double206 using sumOk at 1705241
theorem double208 : Through frozenTables 208 1677297 := afterSlot double207
theorem double210 : Through frozenTables 210 1666005 := afterSlot double208

theorem double0 : ThroughBlocks frozenBlocks 0 2000000 := rfl
theorem double1 : ThroughBlocks frozenBlocks 1 1719877 := double202
theorem double2 : ThroughBlocks frozenBlocks 2 1719689 := double204
theorem double3 : ThroughBlocks frozenBlocks 3 1677297 := double208
theorem double4 : ThroughBlocks frozenBlocks 4 1666005 := double210

theorem double_graph_run : remainingGraph .start frozenBlocks 2000000 = some 1666005 :=
  (advance double0 to double1) <| (advance double1 to double2) <|
    (advance double2 to double3) <| (advance double3 to double4) rfl

theorem double_graph_checked : checkGraph 2000000 frozenDouble = true := by
  have ok : Graph.admissible frozenDouble = true := by decide +kernel
  have run := double_graph_run
  unfold frozenBlocks at run
  rw [checkGraph,ok,run]
  rfl

theorem double_graph_derivable : GraphDerivable frozenDouble :=
  checkGraph_sound _ _ double_graph_checked

#print axioms paths_checked
#print axioms paths_derivable
#print axioms flags_checked
#print axioms flags_derivable
#print axioms flags_bad_reference
#print axioms nextStep
#print axioms halves_checked
#print axioms halves_derivable
#print axioms unsigned_checked
#print axioms unsigned_derivable
#print axioms execution_checked
#print axioms execution_derivable
#print axioms bridge_checked
#print axioms bridge_derivable
#print axioms midpoint_checked
#print axioms midpoint_derivable
#print axioms midpoint_u32_checked
#print axioms midpoint_u32_derivable
#print axioms remaining_checked
#print axioms remaining_derivable
#print axioms iteration_checked
#print axioms iteration_derivable
#print axioms scan_checked
#print axioms scan_derivable
#print axioms unsigned_edges
#print axioms unsigned_graph_run
#print axioms unsigned_graph_checked
#print axioms unsigned_graph_derivable
#print axioms unsigned_graph_refused
#print axioms double_graph_run
#print axioms double_graph_checked
#print axioms double_graph_derivable

open Lean in
run_cmd
  for thm in [``paths_checked, ``paths_derivable, ``flags_checked, ``flags_derivable,
              ``flags_bad_reference, ``nextStep, ``halves_checked, ``halves_derivable,
              ``unsigned_checked, ``unsigned_derivable, ``execution_checked, ``execution_derivable,
              ``bridge_checked, ``bridge_derivable, ``midpoint_checked, ``midpoint_derivable,
              ``midpoint_u32_checked, ``midpoint_u32_derivable,
              ``remaining_checked, ``remaining_derivable,
              ``iteration_checked, ``iteration_derivable, ``scan_checked, ``scan_derivable,
              ``unsigned_edges, ``unsigned_graph_run, ``unsigned_graph_checked,
              ``unsigned_graph_derivable, ``unsigned_graph_refused,
              ``double_graph_run, ``double_graph_checked, ``double_graph_derivable] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
