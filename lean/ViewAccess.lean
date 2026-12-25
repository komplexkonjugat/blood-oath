import ViewTrace

open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def viewSplit379 := graphSplit% "views" 378 after view378
theorem view379 : Through viewTables 379 1104301 := chunkedStep view378 using viewSplit379 at 1191224
theorem view389 : Through viewTables 389 1094891 := afterSlot view379
theorem view393 : Through viewTables 393 1082247 := afterSlot view389
theorem view394 : Through viewTables 394 1076825 := afterSlot view393
