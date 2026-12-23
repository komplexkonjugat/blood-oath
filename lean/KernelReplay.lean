import Oath
import Oath.Frame
import Lean

/- Reify the decoded tables as Lean data. Reading the bytes and
   identifying the file are external steps. The actual acceptance proof
   is by kernel reduction on those literals, independent of the CLI. -/
open Oath
deriving instance Lean.ToExpr for Oath.Prim
deriving instance Lean.ToExpr for Oath.Node
deriving instance Lean.ToExpr for Oath.Declaration

elab "oathTables% " file:str : term => do
  let some root ← IO.getEnv "OATH_PROOFS" | throwError "set OATH_PROOFS to the release proofs directory"
  let name := file.getString
  let s ← Frame.readFile (System.FilePath.mk root / s!"{name}.ocs")
  let p ← Frame.readFile (System.FilePath.mk root / s!"{name}.ocp")
  let .ok data := Frame.decode s p | throwError "invalid {name} frames"
  return Lean.toExpr data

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

abbrev Tables := Oath.Module × List Terms
def halves : Tables := oathTables% "halves"
def unsigned : Tables := oathTables% "unsigned"
def execution : Tables := oathTables% "execution"
def bridge : Tables := oathTables% "bridge"
def midpoint : Tables := oathTables% "midpoint"
def midpoint_u32 : Tables := oathTables% "midpoint_u32"
def iteration : Tables := oathTables% "iteration"
def scan : Tables := oathTables% "first"

def witnesses (d : Tables) (n : Nat) := ((d.1.take n).filter (·.definition.isNone)).length
abbrev Through (d : Tables) (n gas : Nat) :=
  remaining .start (d.1.take n) (d.2.take (witnesses d n)) 2000000 = some gas

theorem nextStep {d : Tables} {i j gas left : Nat}
    (h : Through d i gas) (a : i ≤ j) (b : witnesses d i ≤ witnesses d j)
    (r : remaining (validAfter h) ((d.1.drop i).take (j-i))
      ((d.2.drop (witnesses d i)).take (witnesses d j - witnesses d i)) gas = some left) :
    Through d j left := by
  have c := chain h r
  rw [← List.take_add, ← List.take_add, Nat.add_sub_of_le a, Nat.add_sub_of_le b] at c
  exact c

local macro "afterSlot " h:ident : term =>
  `(nextStep $h (by decide) (by decide) (by decide +kernel))

theorem slot13 : Through midpoint 13 1988396 := by decide +kernel
theorem slot27 : Through midpoint 27 1976234 := afterSlot slot13
theorem slot31 : Through midpoint 31 1962129 := afterSlot slot27
theorem slot45 : Through midpoint 45 1945699 := afterSlot slot31
theorem slot49 : Through midpoint 49 1937447 := afterSlot slot45
theorem slot55 : Through midpoint 55 1921403 := afterSlot slot49
theorem slot65 : Through midpoint 65 1909214 := afterSlot slot55
theorem slot69 : Through midpoint 69 1896024 := afterSlot slot65
theorem slot72 : Through midpoint 72 1880699 := afterSlot slot69
theorem slot80 : Through midpoint 80 1866740 := afterSlot slot72
theorem slot81 : Through midpoint 81 1831751 := afterSlot slot80
theorem slot82 : Through midpoint 82 1793797 := afterSlot slot81
theorem slot105 : Through midpoint 105 1777864 := afterSlot slot82
theorem slot113 : Through midpoint 113 1768819 := afterSlot slot105
theorem slot121 : Through midpoint 121 1756821 := afterSlot slot113
theorem slot125 : Through midpoint 125 1743812 := afterSlot slot121
theorem slot126 : Through midpoint 126 1726778 := afterSlot slot125
theorem slot128 : Through midpoint 128 1718909 := afterSlot slot126

-- Only the concrete entry and admission witness differ at the other width.
theorem common32 : Through midpoint_u32 126 1726778 := slot126
theorem wide128 : Through midpoint_u32 128 1714061 := afterSlot common32

theorem order45 : Through halves 45 1945699 := slot45
theorem halves50 : Through halves 50 1934610 := afterSlot order45
theorem run105 : Through execution 105 1777864 := slot105
theorem execution114 : Through execution 114 1765451 := afterSlot run105

-- The scan adds a finite iteration rule to the same arithmetic base.
theorem scan125 : Through scan 125 1743812 := slot125
theorem scan140 : Through scan 140 1732176 := afterSlot scan125
theorem scan142 : Through scan 142 1718080 := afterSlot scan140
theorem scan146 : Through scan 146 1705399 := afterSlot scan142
theorem scan147 : Through scan 147 1704868 := afterSlot scan146
theorem scan148 : Through scan 148 1686221 := afterSlot scan147
theorem scan150 : Through scan 150 1681436 := afterSlot scan148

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
theorem iteration_derivable : ModuleDerivable iteration.1 iteration.2 :=
  checkModule_sound _ _ _ iteration_checked
theorem scan_derivable : ModuleDerivable scan.1 scan.2 :=
  checkModule_sound _ _ _ scan_checked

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
#print axioms iteration_checked
#print axioms iteration_derivable
#print axioms scan_checked
#print axioms scan_derivable

open Lean in
run_cmd
  for thm in [``paths_checked, ``paths_derivable, ``flags_checked, ``flags_derivable,
              ``flags_bad_reference, ``nextStep, ``halves_checked, ``halves_derivable,
              ``unsigned_checked, ``unsigned_derivable, ``execution_checked, ``execution_derivable,
              ``bridge_checked, ``bridge_derivable, ``midpoint_checked, ``midpoint_derivable,
              ``midpoint_u32_checked, ``midpoint_u32_derivable,
              ``iteration_checked, ``iteration_derivable, ``scan_checked, ``scan_derivable] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
