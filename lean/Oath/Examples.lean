import Oath.Module

/- Small kernel-computed examples. The first pair uses a transparent
   computation and then refers to an opaque proof by its absolute slot.
   The last claim would be true if that opaque proof could be unfolded. -/
namespace Oath.Examples

def spec : Module := [
  ⟨"one", [.con .nat], some [.con .zero, .con .succ, .app 1 0]⟩,
  ⟨"witness", [.con .nat], none⟩,
  ⟨"useWitness", [.con .nat], none⟩,
  ⟨"unfoldOne", [.con .id, .con .nat, .app 0 1, .glob 0, .app 2 3,
      .con .succ, .con .zero, .app 5 6, .app 4 7], none⟩]

def evidence : List Terms := [
  [.glob 0], [.glob 1], [.con .refl, .con .nat, .app 0 1, .glob 0, .app 2 3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : checkModule 10000 spec evidence = true := by decide

theorem derivation : ModuleDerivable spec evidence := checkModule_sound _ _ _ checked

example : checkModule 0 spec evidence = false := by decide

def unfoldOpaque : Declaration :=
  ⟨"unfoldWitness", [.con .id, .con .nat, .app 0 1, .glob 1, .app 2 3,
    .glob 0, .app 4 5], none⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem opaque_stuck :
    checkModule 10000 (spec ++ [unfoldOpaque]) (evidence ++ [evidence[2]!]) = false := by decide

end Oath.Examples
