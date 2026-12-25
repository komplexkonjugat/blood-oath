import Oath.BIR.Adequacy
import Oath.BIR.Signed

/- The consumer supplies the two transparent bodies and proves their
   mathematical meanings. Relocation and both root checks use the same
   checked graph. The entry quantifies over Nat; the representation guard
   must follow from the domain, including for the concrete witness. -/
namespace Oath.BIR
open Term Model

structure Frozen where
  name : List Nat
  domain : Term
  function : Term
  witness : Nat

namespace Frozen
variable (c : Frozen)

def Interprets (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ {D : Defs}, Signed D → ∀ n,
    Truth D (c.domain ⋆ numeral n) (dom n) ∧ Denotes D (c.function ⋆ numeral n) (value n)

def shape (p : Program) := p.name = c.name ∧ p.params = [.i64] ∧ p.result = .i64

instance (p : Program) : Decidable (c.shape p) := by unfold shape; infer_instance

def represented (t : Tree) := Tree.check (some (.fits .i64 (.input 0))) t

def post := lam N (ident N ♯0 (glob 203 ⋆ ♯1))

def entry (t : Tree) :=
  N ⇒' glob 198 ⋆ (glob 202 ⋆ ♯0) ⋆ post ⋆ (represented t).code .signed (arguments ♯0 Z)

def live (t : Tree) :=
  let w := numeral c.witness
  glob 101 ⋆ (glob 202 ⋆ w) ⋆ (represented t).code .signed (arguments w Z)

def validate (bytes : List Nat) (g : Graph) :=
  let m := Graph.statements g
  (link .frozen bytes).any fun l =>
    decide (c.witness ≤ 64 ∧ c.shape l.program ∧ definitionAt m 202 = some c.domain ∧
      definitionAt m 203 = some c.function) && signedPins m &&
      matchesRoots m (entry l.tree) (c.live l.tree)

def Returns (p : Program) (value : Nat → Nat) (a : Nat) :=
  a < 2^63 ∧ Completes p .frozen (inputs a 0) (.normal (value a))

structure Adequate (c : Frozen) (dom : Nat → Bool) (value : Nat → Nat) (p : Program) : Prop where
  signature : c.shape p
  point : ∀ a, dom a = true → Returns p value a
  admitted : dom c.witness = true ∧ Returns p value c.witness

private theorem instance_goal (h : Has D f (entry t)) (a : Nat) :
    Has D (f ⋆ numeral a) (glob 198 ⋆ (glob 202 ⋆ numeral a) ⋆
      lam N (ident N ♯0 (glob 203 ⋆ shift 1 (numeral a))) ⋆
        (represented t).code .signed (arguments (numeral a) Z)) := by
  have root := h.applyPi (numeral_has D a)
  simp only [inst,post,ident,sub,Tree.sub_code,arguments_sub,push,up, N,Z] at root
  exact root

theorem sound (l : Signed D) (spec : c.Interprets dom value)
    (d : Red D (glob 202) c.domain) (s : Red D (glob 203) c.function)
    (shape : c.shape p) (recovers : reconstruct p .frozen = some t)
    (general : Has D f (entry t)) (witness : Has D g (c.live t)) :
    c.Adequate dom value p := by
  have domain (a : Nat) : Truth D (glob 202 ⋆ numeral a) (dom a) :=
    (d.conv.fn _).trans (spec l a).1
  have point (a : Nat) (h : dom a = true) : Returns p value a := by
    have ok := domain a
    rw [h] at ok
    have run := l.base.tree l.supported (arguments_denote D a 0) (represented t)
    obtain ⟨normal,_,res⟩ :=
      l.base.onDomain l.onDomain (instance_goal general a) ok run
    let r := ((represented t).eval (inputs a 0)).value
    have eq : Has D _ (ident N (numeral r) (glob 203 ⋆ inst (shift 1 (numeral a)) (numeral r))) :=
      res.cast (.root .beta)
    rw [inst_shift] at eq
    have result : r = value a := path_number eq (.refl _) ((s.conv.fn _).trans (spec l a).2)
    have bound : a < 2^63 := by
      apply Decidable.byContradiction
      intro bad
      change (if decide (a < 2^63) then t.eval (inputs a 0) else Result.fault).normal = true at normal
      rw [decide_eq_false bad] at normal
      contradiction
    rw [Returns,← result]
    exact ⟨bound,normal_execution recovers normal⟩
  have liveProof := l.base.admitted witness (domain c.witness)
    (l.base.tree l.supported (arguments_denote D c.witness 0) (represented t))
  exact ⟨shape,point,liveProof.1,point c.witness liveProof.1⟩

theorem checkGraph_adequate (spec : c.Interprets dom value) (ok : checkGraph fuel g = true)
    (accept : c.validate bytes g = true) :
    ∃ p, decode bytes = some p ∧ c.Adequate dom value p := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,t,a,r,good⟩ := linked accept
  obtain ⟨head,roots⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨shape,pins⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨_,sig,d,s⟩ := of_decide_eq_true shape
  obtain ⟨l,entryProof,liveProof⟩ := checked_roots h roots
  exact ⟨p,a,c.sound (signed_of_checked h l pins) spec (checked_def h d) (checked_def h s)
    sig r entryProof liveProof⟩

end Frozen
end Oath.BIR
