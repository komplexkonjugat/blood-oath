import ViewPrefix

open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def viewSplit339 := graphSplit% "views" 338 after view338
theorem view339 : Through viewTables 339 1305774 := chunkedStep view338 using viewSplit339 at 1427049
theorem view341 : Through viewTables 341 1301729 := afterSlot view339
def viewThm342 : Term × Term := viewTheorem% 341
theorem view342 : Through viewTables 342 1285008 := largeStep view341 using viewThm342 at 1301728
theorem view357 : Through viewTables 357 1272105 := afterSlot view342
theorem view360 : Through viewTables 360 1260635 := afterSlot view357
theorem view365 : Through viewTables 365 1251509 := afterSlot view360
theorem view370 : Through viewTables 370 1239983 := afterSlot view365
def viewThm371 : Term × Term := viewTheorem% 370
theorem view371 : Through viewTables 371 1229130 := largeStep view370 using viewThm371 at 1239982
theorem view372 : Through viewTables 372 1227104 := afterSlot view371
def viewThm373 : Term × Term := viewTheorem% 372
theorem view373 : Through viewTables 373 1214442 := largeStep view372 using viewThm373 at 1227103
def viewThm374 : Term × Term := viewTheorem% 373
theorem view374 : Through viewTables 374 1209217 := largeStep view373 using viewThm374 at 1214441
theorem view377 : Through viewTables 377 1201407 := afterSlot view374
def viewThm378 : Term × Term := viewTheorem% 377
theorem view378 : Through viewTables 378 1191225 := largeStep view377 using viewThm378 at 1201406
