import Replay

/- Shared machine library. Reify only the first segment of the selected
   comparison. Other artifacts can use any prefix by matching the exact
   relocated statements, proof tables and remaining counter. -/
open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "machineTables%" : term => do
  let some root := (← readGraph "equiv").head? | throwError "empty comparison"
  unless root.deps.isEmpty && root.spec.length == 202 do throwError "expected machine library"
  return Lean.toExpr (root.spec,root.proofs)

def machineTables : Tables := machineTables%

theorem slot6 : Through machineTables 6 1994183 := by decide +kernel
theorem slot13 : Through machineTables 13 1993150 := afterSlot slot6
theorem slot21 : Through machineTables 21 1987693 := afterSlot slot13
theorem slot27 : Through machineTables 27 1985704 := afterSlot slot21
theorem slot31 : Through machineTables 31 1976055 := afterSlot slot27
theorem slot45 : Through machineTables 45 1965110 := afterSlot slot31
theorem slot49 : Through machineTables 49 1960529 := afterSlot slot45
theorem slot50 : Through machineTables 50 1957144 := afterSlot slot49
theorem slot55 : Through machineTables 55 1949355 := afterSlot slot50
theorem slot65 : Through machineTables 65 1941546 := afterSlot slot55
theorem slot69 : Through machineTables 69 1934281 := afterSlot slot65
theorem slot72 : Through machineTables 72 1924907 := afterSlot slot69
theorem slot80 : Through machineTables 80 1916927 := afterSlot slot72
theorem slot81 : Through machineTables 81 1900177 := afterSlot slot80
theorem slot82 : Through machineTables 82 1881624 := afterSlot slot81
theorem slot105 : Through machineTables 105 1872673 := afterSlot slot82
theorem slot113 : Through machineTables 113 1867515 := afterSlot slot105
theorem slot121 : Through machineTables 121 1860510 := afterSlot slot113
theorem slot125 : Through machineTables 125 1852963 := afterSlot slot121
theorem slot136 : Through machineTables 136 1841735 := afterSlot slot125
theorem slot140 : Through machineTables 140 1832085 := afterSlot slot136
theorem slot146 : Through machineTables 146 1820786 := afterSlot slot140
theorem slot155 : Through machineTables 155 1809934 := afterSlot slot146
theorem slot165 : Through machineTables 165 1800816 := afterSlot slot155
theorem slot179 : Through machineTables 179 1787004 := afterSlot slot165
theorem slot181 : Through machineTables 181 1786754 := afterSlot slot179

elab "machineTheorem% " slot:num : term => reifyTheorem machineTables slot.getNat
def divmodEq : Term × Term := machineTheorem% 181
theorem slot182 : Through machineTables 182 1760736 := largeStep slot181 using divmodEq at 1786753
theorem slot183 : Through machineTables 183 1756014 := afterSlot slot182
def divmodUnique : Term × Term := machineTheorem% 183
theorem slot184 : Through machineTables 184 1741016 := largeStep slot183 using divmodUnique at 1756013
theorem slot186 : Through machineTables 186 1739165 := afterSlot slot184
theorem slot194 : Through machineTables 194 1726834 := afterSlot slot186
theorem machine202 : Through machineTables 202 1719877 := afterSlot slot194
