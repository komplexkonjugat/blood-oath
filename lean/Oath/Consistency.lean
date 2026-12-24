import Oath.Preservation
import Oath.Primitives

/- The fundamental lemma and consistency. A semantic environment may
   interpret an opaque theorem by its checked witness. Syntactic conversion
   never gains that rule. A single ambient model is used for the entire
   induction over the ordered prefix, including all earlier conversions. -/
namespace Oath
open Term
namespace Model
variable {D : Defs} {E : Env} {Γ : Ctx}

def Locals (D : Defs) (Γ : Ctx) (σ : Nat → Term) :=
  ∀ ⦃i A⦄, Lookup Γ i A → Has D (σ i) (sub σ A)

def Globals (D : Defs) (E : Env) :=
  ∀ ⦃i : Nat⦄ ⦃b : Binding⦄, E[i]? = some b → Has D (glob i) b.ty

def Includes (D : Defs) (E : Env) :=
  ∀ ⦃i : Nat⦄ ⦃b : Binding⦄, E[i]? = some b → D i = some b.body

theorem Locals.push (s : Locals D Γ σ) (v : Has D x (sub σ A)) :
    Locals D (A :: Γ) (push x σ) := by
  have eq (B : Term) : sub (Term.push x σ) (shift 1 B) = sub σ B := by
    rw [shift, sub_rename]
    rfl
  intro i B l
  cases l with
  | here => rw [eq]; exact v
  | there k => rw [eq]; exact s k

theorem fundamental (env : Globals D E) (ext : Extends (defs E) D) (s : Locals D Γ σ)
    (h : Ty E Γ t A) : Has D (sub σ t) (sub σ A) := by
  induction h generalizing σ with
  | var l => exact s l
  | glob p cl => rw [cl]; exact env p
  | con => rw [signature_closed _]; exact primitive _ _
  | univ => exact .universe
  | pi _ _ i j =>
    rw [sub]
    apply Has.product (i s)
    intro x p
    rw [inst_up]
    exact j (s.push p)
  | lam _ _ i j =>
    rw [sub, sub]
    apply Has.introPi (i s).type
    intro x p
    rw [inst_up]
    have v := j (s.push p)
    apply Has.change v
    rw [← inst_up]
    exact (Conv.root .beta).symm
  | app _ _ i j =>
    rw [sub_inst]
    exact (i s).applyPi (j s)
  | conv _ eq i => exact (i s).cast ((eq.extend ext).sub σ)

theorem Includes.extend (p : Includes D E) : Extends (defs E) D := by
  intro i t h
  cases e : E[i]? with
  | none => simp [defs, e] at h
  | some b =>
    simp [defs, e] at h
    rw [← h.2]
    exact p e

theorem inhabit (g : Globals D E) (e : Includes D E) (h : Ty E [] t A) : Has D t A := by
  have p := fundamental (σ := var) g e.extend (by intro i T l; cases l) h
  simpa using p

theorem globals (v : Valid E) (p : Includes D E) : Globals D E := by
  induction v with
  | start => intro i b h; simp at h
  | @extend E b _ c ih =>
    have inc : Includes D E := by
      intro i d get
      apply p
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
      exact get
    have g := ih inc
    intro i d get
    by_cases h : i < E.length
    · rw [List.getElem?_append_left h] at get
      exact g get
    · have lt := (List.getElem?_eq_some_iff.mp get).choose
      simp at lt
      have eq : i = E.length := by omega
      have body := p get
      subst i
      simp at get
      subst d
      exact (inhabit g inc c.2).change (Conv.ofPar (.delta body c.2.closed)).symm

def interpretation (E : Env) : Defs := fun i => E[i]?.map Binding.body

theorem sound (v : Valid E) (h : Ty E [] t A) : Has (interpretation E) t A := by
  have p : Includes (interpretation E) E := by
    intro i b e
    simp [interpretation, e]
  exact inhabit (globals v p) p h

end Model

def contradictionType := con .id ⋆ con .bool ⋆ con .yes ⋆ con .no
def Consistent (E : Env) := ¬ ∃ t, Ty E [] t contradictionType

theorem module_consistency (v : Valid E) : Consistent E := by
  rintro ⟨t,h⟩
  exact (Model.sound v h).path.1.boolNe

theorem consistency :
    ¬ ∃ t, Ty [] [] t (con .id ⋆ con .bool ⋆ con .yes ⋆ con .no) :=
  module_consistency .start

theorem extension_consistency (v : Valid E) (h : Checks E t A) (transparent : Bool) :
    Consistent (E ++ [⟨A,t,transparent⟩]) :=
  module_consistency (.extend v h)

end Oath
