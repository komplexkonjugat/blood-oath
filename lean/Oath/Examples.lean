import Oath.Graph

/- Small kernel-computed examples. The first pair uses a transparent
   computation and then refers to an opaque proof by its absolute slot.
   The `unfoldOpaque` claim would be true if that proof could be unfolded. -/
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

/- Framing and checksums play no role in these refusals. An inaccessible
   cycle still violates the table discipline. A constructor with the wrong
   index and a dead branch with the wrong type must both fail inference. -/
def natGoal : Module := [⟨"n", [.con .nat], none⟩]

theorem unused_cycle :
    checkModule 10000 natGoal [[.app 0 0, .con .zero]] = false := by decide

def oneVector : Module :=
  [⟨"one", [.con .vector,.con .nat,.app 0 1,.con .succ,.con .zero,.app 3 4,.app 2 5], none⟩]

theorem wrong_index :
    checkModule 10000 oneVector [[.con .nil,.con .nat,.app 0 1]] = false := by decide

-- BoolElim (λ _ => Nat) Zero False True
def badBranch : Terms :=
  [.con .boolElim, .con .bool, .con .nat, .lam 1 2, .app 0 3, .con .zero,
   .app 4 5, .con .no, .app 6 7, .con .yes, .app 8 9]

set_option maxRecDepth 8192 in
theorem ignored_branch :
    checkModule 10000 natGoal [badBranch] = false := by decide

-- A,B,C,D,E,root. Both B and C call their theorem `token`. D sees
-- [A,B,C]; E sees [A,C,B] and its local declarations start at 3, not 4.
def diamond : Graph := [
  ⟨[],[⟨"T",[.univ 0],some [.con .nat]⟩],[]⟩,
  ⟨[0],[⟨"token",[.glob 0],none⟩],[[.con .zero]]⟩,
  ⟨[0],[⟨"token",[.con .bool],none⟩],[[.con .yes]]⟩,
  ⟨[1,2],[⟨"left",[.glob 0],none⟩],[[.glob 1]]⟩,
  ⟨[2,1],[⟨"right",[.glob 0],none⟩,⟨"flag",[.con .bool],some [.glob 1]⟩,
    ⟨"again",[.glob 0],none⟩],[[.glob 2],[.glob 3]]⟩,
  ⟨[3,4],[⟨"final",[.glob 0],none⟩],[[.glob 6]]⟩]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem diamond_order :
    ((Graph.layout diamond)[4]?.map (·.slots.toList)) = some [0,2,1] := by decide +kernel

theorem diamond_checked : checkGraph 10000 diamond = true := by decide +kernel

theorem diamond_derivable : GraphDerivable diamond := checkGraph_sound _ _ diamond_checked

theorem diamond_sibling :
    checkGraph 10000 (diamond.set 2 {diamond[2]! with proofs := [[.glob 1,.con .yes]]}) = false :=
  by decide +kernel

theorem diamond_dependency :
    checkGraph 10000 (diamond.set 1 {diamond[1]! with proofs := [[.con .yes]]}) = false :=
  by decide +kernel

theorem diamond_reordered :
    checkGraph 10000 (diamond.set 4 {diamond[4]! with deps := [1,2]}) = false :=
  by decide +kernel

end Oath.Examples
