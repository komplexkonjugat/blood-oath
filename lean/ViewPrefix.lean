import LoopReplay
import Checks.Views

/- Share the actual 219 checked machine and loop slots. Expand the
   standalone views DAG once, including all proof tables. Each of the
   large trace inductions is split at metered synthesis boundaries. -/

open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "viewTables%" : term => do
  let g ← readGraph "views"
  return Lean.toExpr (Graph.statements g, Graph.proofs g)

def viewTables : Tables := viewTables%
elab "viewTheorem% " slot:num : term => reifyTheorem viewTables slot.getNat
theorem view219 : Through viewTables 219 1697801 := countdown219
theorem view227 : Through viewTables 227 1686423 := afterSlot view219
theorem view232 : Through viewTables 232 1676329 := afterSlot view227
theorem view243 : Through viewTables 243 1663119 := afterSlot view232
theorem view251 : Through viewTables 251 1651526 := afterSlot view243
def viewThm252 : Term × Term := viewTheorem% 251
theorem view252 : Through viewTables 252 1642507 := largeStep view251 using viewThm252 at 1651525
theorem view262 : Through viewTables 262 1630228 := afterSlot view252
theorem view267 : Through viewTables 267 1617610 := afterSlot view262
theorem view279 : Through viewTables 279 1609536 := afterSlot view267
theorem view284 : Through viewTables 284 1597869 := afterSlot view279
def viewThm285 : Term × Term := viewTheorem% 284
theorem view285 : Through viewTables 285 1586911 := largeStep view284 using viewThm285 at 1597868
theorem view289 : Through viewTables 289 1577643 := afterSlot view285
theorem view306 : Through viewTables 306 1566609 := afterSlot view289
theorem view308 : Through viewTables 308 1565309 := afterSlot view306
def viewThm309 : Term × Term := viewTheorem% 308
theorem view309 : Through viewTables 309 1546443 := largeStep view308 using viewThm309 at 1565308
theorem view310 : Through viewTables 310 1542975 := afterSlot view309
def viewThm311 : Term × Term := viewTheorem% 310
theorem view311 : Through viewTables 311 1529375 := largeStep view310 using viewThm311 at 1542974
def viewThm312 : Term × Term := viewTheorem% 311
theorem view312 : Through viewTables 312 1521516 := largeStep view311 using viewThm312 at 1529374
theorem view315 : Through viewTables 315 1514736 := afterSlot view312
def viewThm316 : Term × Term := viewTheorem% 315
theorem view316 : Through viewTables 316 1500753 := largeStep view315 using viewThm316 at 1514735
theorem view326 : Through viewTables 326 1490305 := afterSlot view316
theorem view329 : Through viewTables 329 1481449 := afterSlot view326
theorem view330 : Through viewTables 330 1474381 := afterSlot view329
def viewThm331 : Term × Term := viewTheorem% 330
theorem view331 : Through viewTables 331 1463096 := largeStep view330 using viewThm331 at 1474380
theorem view334 : Through viewTables 334 1451412 := afterSlot view331
theorem view335 : Through viewTables 335 1448183 := afterSlot view334
def viewThm336 : Term × Term := viewTheorem% 335
theorem view336 : Through viewTables 336 1439936 := largeStep view335 using viewThm336 at 1448182
theorem view337 : Through viewTables 337 1434450 := afterSlot view336
def viewThm338 : Term × Term := viewTheorem% 337
theorem view338 : Through viewTables 338 1427050 := largeStep view337 using viewThm338 at 1434449
