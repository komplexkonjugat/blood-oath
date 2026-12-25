import Oath.BIR.Claims
import Oath.BIR.Decode
import Oath.BIR.Simulation

/- A link pairs a decoded machine with the tree obtained by walking that
   machine. The two checked roots must agree with the consumer's choice
   of specification, input binders, tree and witness. -/
namespace Oath.BIR
open Term Model

structure Link where
  program : Program
  tree : Tree

def link (mode : Mode) (bytes : List Nat) : Option Link := do
  let p ← decode bytes
  return ⟨p,← reconstruct p mode⟩

def matchesRoots (m : Module) (entry live : Term) :=
  pinned m && decide (theoremAt m (m.length-2) = some entry) &&
    decide (theoremAt m (m.length-1) = some live)

theorem checked_roots (h : Derives [] m ps E) (ok : matchesRoots m entry live = true) :
    Library (interpretation E) ∧
      Has (interpretation E) (glob (m.length-2)) entry ∧
      Has (interpretation E) (glob (m.length-1)) live := by
  simp only [matchesRoots,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨library_of_checked h ok.1.1,checked_root h ok.1.2,checked_root h ok.2⟩

theorem linked (ok : (link mode bytes).any check = true) :
    ∃ p t, decode bytes = some p ∧ reconstruct p mode = some t ∧ check ⟨p,t⟩ = true := by
  simp only [link,Option.bind_eq_bind,Option.pure_def] at ok
  cases a : decode bytes with
  | none => simp [a] at ok
  | some p =>
    cases b : reconstruct p mode with
    | none => simp [a,b] at ok
    | some t => exact ⟨p,t,rfl,b,by simpa only [a,b,Option.bind_some,Option.any_some] using ok⟩

/-- Totality includes an actual finite derivation. No stuck, divergent,
    trapping, or inferred-gap derivation can compete with a normal one. -/
def Completes (p : Program) (mode : Mode) (x : Nat → Nat) (o : Outcome) :=
  Executes p mode x o ∧ ¬ Diverges (step p mode 0) (start p x) ∧
    ∀ z, Executes p mode x z → z = o

theorem completes (h : Executes p mode x o) : Completes p mode x o :=
  ⟨h,Finishes.terminates h,fun _ e => Finishes.deterministic e h⟩

-- A separate definedness guard (source requires, or a signed
-- representation check) cannot synthesize a return or an exclusion.
theorem check_transparent (c : Option Test) (t : Tree) (x : Nat → Nat)
    (h : (Tree.check c t).eval x ≠ .fault) :
    (Tree.check c t).eval x = t.eval x := by
  rw [Tree.check_eval] at h ⊢
  split <;> simp_all

theorem normal_execution (r : reconstruct p mode = some t)
    (h : ((Tree.check c t).eval x).normal = true) :
    Completes p mode x (.normal ((Tree.check c t).eval x).value) := by
  have clear := check_transparent c t x (by intro bad; rw [bad] at h; contradiction)
  obtain ⟨o,fin,_,eq⟩ := reconstruct_sound r x
  rw [clear,← eq] at h ⊢
  cases o <;> first | contradiction | exact completes fin

theorem denied_execution (r : reconstruct p .contract = some t)
    (h : ((Tree.check c t).eval x).excluded = true) :
    Completes p .contract x .denied := by
  have clear := check_transparent c t x (by intro bad; rw [bad] at h; contradiction)
  obtain ⟨o,fin,_,eq⟩ := reconstruct_sound r x
  rw [clear,← eq] at h
  cases o <;> first | contradiction | exact completes fin

def inputs (a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _ => 0

def arguments (a b : Term) : Nat → Term
  | 0 => a
  | 1 => b
  | _ => Z

theorem arguments_sub : (fun i => sub σ (arguments a b i)) = arguments (sub σ a) (sub σ b) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem arguments_denote (D : Defs) (a b : Nat) :
    ∀ i, Denotes D (arguments (numeral a) (numeral b) i) (inputs a b i) := by
  intro i
  cases i with
  | zero => exact .refl _
  | succ i => cases i <;> exact .refl _

end Oath.BIR
