import Oath.BIR.Frozen

/- Reproduce a scalar OCV2 observation on the decoded Report program.
   The proof graph establishes domain membership and, for a mismatch,
   the mathematical answer. Neither the header nor a failed safety
   obligation can supply an execution. -/
namespace Oath.BIR
open Term Model

inductive Failure where
  | mismatch (expected observed : Nat)
  | trap (kind : Trap) (site : Origin)
  deriving Repr, DecidableEq

def Failure.outcome : Failure → Outcome
  | .mismatch _ v => .normal v
  | .trap k i => .trap k i

namespace Frozen
variable (c : Frozen)

def counterRoots (x : Nat) (m : Module) : Failure → Bool
  | .trap .. => decide (theoremAt m (m.length-1) = some (holdsT (glob 202 ⋆ compact x)))
  | .mismatch want got =>
    decide (want ≠ got ∧ want < 2^63 ∧ got < 2^63 ∧
      theoremAt m (m.length-2) = some (holdsT (glob 202 ⋆ compact x)) ∧
      theoremAt m (m.length-1) = some (ident N (glob 203 ⋆ compact x) (compact want)))

def validateCounter (x : Nat) (bad : Failure) (bytes : List Nat) (g : Graph) (steps : Nat) :=
  let m := Graph.statements g
  (linkRun .frozen bytes).any fun (p,_) =>
    libraries g false false && pinned m && signedPins m && counterRoots x m bad &&
      decide (x < 2^63 ∧ c.shape p ∧ definitionAt m 202 = some c.domain ∧
        definitionAt m 203 = some c.function ∧
        runSteps p .frozen 0 steps (start p (inputs x 0)) = some bad.outcome)

theorem counter_sound {bad : Failure} (h : Derives [] m ps E) (l : Signed (interpretation E))
    (spec : c.Interprets dom value) (d : definitionAt m 202 = some c.domain)
    (s : definitionAt m 203 = some c.function) (ok : counterRoots x m bad = true) :
    dom x = true ∧ bad.outcome ≠ .normal (value x) := by
  have num := l.supported.number x
  have inside : Truth (interpretation E) (glob 202 ⋆ compact x) (dom x) :=
    ((checked_def h d).conv.app num).trans (spec l x).1
  cases bad with
  | trap => exact ⟨l.base.holds_elim (checked_root h (of_decide_eq_true ok)) inside,by nofun⟩
  | mismatch want got =>
    obtain ⟨diff,_,_,guard,expected⟩ := of_decide_eq_true ok
    have ref : Denotes (interpretation E) (glob 203 ⋆ compact x) (value x) :=
      ((checked_def h s).conv.app num).trans (spec l x).2
    have answer := path_number (checked_root h expected) ref (l.supported.number want)
    exact ⟨l.base.holds_elim (checked_root h guard) inside,
      fun e => diff (answer.symm.trans (Outcome.normal.inj e).symm)⟩

theorem checkGraph_refutes {bad : Failure} (spec : c.Interprets dom value)
    (ok : checkGraph fuel g = true) (valid : c.validateCounter x bad bytes g steps = true) :
    (∃ p, decode bytes = some p ∧ dom x = true ∧
      Completes p .frozen (inputs x 0) bad.outcome ∧ bad.outcome ≠ .normal (value x)) ∧
    ∀ k candidate, checkGraph k candidate = true → c.validate bytes candidate = false := by
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,_,dec,_,a⟩ := linked_run valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨_,lib⟩,pins⟩,roots⟩,_,_,d,s,run⟩ := a
  have l := signed_of_checked h (library_of_checked h lib) pins
  obtain ⟨safe,wrong⟩ := c.counter_sound h l spec d s roots
  have fin := runSteps_sound run
  exact ⟨⟨p,dec,safe,completes fin,wrong⟩,fun _ _ => c.refuse_mismatch spec dec safe fin wrong⟩

end Frozen
end Oath.BIR
