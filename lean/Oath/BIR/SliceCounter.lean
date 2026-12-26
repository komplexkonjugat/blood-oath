import Oath.BIR.SliceAdequacy

/- A pointwise graph supplies only a domain proof and, for a value
   mismatch, a reference result. Reconstruct the statements and run the
   decoded Library directly. Failed inferred bounds, stuck states and
   observer exhaustion have no corresponding counterexample constructor. -/
namespace Oath.BIR.Slice
open Term Model

inductive Failure where
  | mismatch (expected observed : Nat)
  | trap (kind : Trap) (site : Origin)
  deriving Repr, DecidableEq

def Failure.outcome : Failure → Outcome
  | .mismatch _ v => .normal v
  | .trap k i => .trap k i

namespace Spec
variable (c : Spec)

def counterRoots (xs : Inputs) (m : Module) : Failure → Bool
  | .trap .. => decide (theoremAt m (m.length-1) = some (holdsT (c.safe (actual xs))))
  | .mismatch want got =>
    decide (want ≠ got ∧ want < 2^c.result.width ∧ got < 2^c.result.width ∧
      theoremAt m (m.length-2) = some (holdsT (c.exactAt (actual xs))) ∧
      theoremAt m (m.length-1) = some (ident N (applyAll (glob c.reference) (actual xs)) (compact want)))

def validateCounter (point : Request) (failure : Failure) (bytes : List Nat) (g : Graph)
    (steps : Nat) :=
  let m := Graph.statements g
  let xs := point.witness
  (decode bytes).any fun p =>
    Slice.pinned m && c.pinned m && c.counterRoots xs m failure &&
      decide (p.main.name = point.name ∧ p.leaves.map (·.2.name) = point.leaf.toList ∧
        p.main.params = c.params ∧ p.main.result = c.result ∧ xs.map Arg.ty = c.params ∧
        observe p (views xs) steps (start p.main (scalars xs)) = some failure.outcome)

theorem counter_sound {failure : Failure} (h : Derives [] m ps E) (l : Pins (interpretation E))
    (eq : c.Equations (interpretation E)) (spec : c.Interprets s)
    (ty : xs.map Arg.ty = c.params) (ok : c.counterRoots xs m failure = true) :
    s.safe xs = true ∧ ∀ n, s.post xs n → failure.outcome ≠ .normal n := by
  have dom := c.safe_denotes l eq spec ty
  cases failure with
  | trap k i =>
    exact ⟨l.words.base.holds_elim (checked_root h (of_decide_eq_true ok)) dom,by intro n _; nofun⟩
  | mismatch want got =>
    obtain ⟨diff,_,_,guard,expected⟩ := of_decide_eq_true ok
    obtain ⟨_,_,test,ref⟩ := spec.read l eq xs ty
    have inside := l.words.base.holds_elim (checked_root h guard) (l.words.base.both dom test)
    obtain ⟨safe,exactAt⟩ := Bool.and_eq_true_iff.mp inside
    have answer := path_number (checked_root h expected) ref (l.number want)
    refine ⟨safe,?_⟩
    intro n post same
    exact diff (answer.symm.trans ((post.2 exactAt).symm.trans (Outcome.normal.inj same).symm))

theorem checkGraph_refutes {point : Request} {failure : Failure} (spec : c.Interprets s)
    (ok : checkGraph fuel g = true)
    (valid : c.validateCounter point failure bytes g steps = true) :
    (∃ p, decode bytes = some p ∧ s.safe point.witness = true ∧
      Completes p (views point.witness) (scalars point.witness) failure.outcome ∧
      ∀ n, s.post point.witness n → failure.outcome ≠ .normal n) ∧
    ∀ r k candidate, checkGraph k candidate = true → c.validate r bytes candidate = false := by
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,dec,a⟩ := any_ok valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨lib,pins⟩,roots⟩,_,_,_,_,ty,run⟩ := a
  obtain ⟨safe,wrong⟩ := c.counter_sound h (pins_of_checked h lib) (c.equations h pins) spec ty roots
  have fin := observe_sound run
  exact ⟨⟨p,dec,safe,completes fin,wrong⟩,fun _ _ _ => c.refuse spec dec ty safe fin wrong⟩

end Spec
end Oath.BIR.Slice
