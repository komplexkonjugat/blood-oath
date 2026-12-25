import LoopReplay

/- The flat contract has the same 219-slot prefix as countdown. The
   large proof checks the precondition twice: exclusion at the entry
   and a positive argument for every subsequent recursive activation. -/
open Oath Oath.Segments Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def recedeTables : Tables := oathTables% "recede"
theorem recede219 : Through recedeTables 219 1697801 := countdown219
theorem recede233 : Through recedeTables 233 1689192 := afterSlot recede219
theorem recede240 : Through recedeTables 240 1678564 := afterSlot recede233
def recedeEntry := moduleSplit% "recede" 240 after recede240
theorem recede241 : Through recedeTables 241 1439232 :=
  chunkedStep recede240 using recedeEntry at 1678563
theorem recede242 : Through recedeTables 242 1432268 := afterSlot recede241
theorem recede_checked : checkModule 2000000 recedeTables.1 recedeTables.2 = true :=
  closeModule recede242 (by decide +kernel)

#print axioms recede_checked
