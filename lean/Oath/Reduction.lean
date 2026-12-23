import Oath.Syntax

/- Shared, untyped computational rules. In particular, the fourth argument
   of Cons is the tail, its second argument supplies the predecessor, and
   the eliminator's parameter is retained in the recursive call. Nothing
   here presumes that the erased parameters agree. -/
namespace Oath
open Term

inductive Root : Term → Term → Term → Prop where
  | beta : Root (lam A b) x (inst b x)
  | nz : Root (con .natElim ⋆ P ⋆ z ⋆ s) (con .zero) z
  | ns : Root (con .natElim ⋆ P ⋆ z ⋆ s) (con .succ ⋆ n)
      (s ⋆ n ⋆ (con .natElim ⋆ P ⋆ z ⋆ s ⋆ n))
  | vz : Root (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ m) (con .nil ⋆ A') z
  | vs : Root (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ m) (con .cons ⋆ A' ⋆ n ⋆ x ⋆ xs)
      (s ⋆ n ⋆ x ⋆ xs ⋆ (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ n ⋆ xs))
  | j : Root (con .idElim ⋆ A ⋆ x ⋆ P ⋆ d ⋆ y) (con .refl ⋆ A' ⋆ x') d
  | fst : Root (con .first ⋆ A ⋆ B) (con .pair ⋆ A' ⋆ B' ⋆ x ⋆ y) x
  | snd : Root (con .second ⋆ A ⋆ B) (con .pair ⋆ A' ⋆ B' ⋆ x ⋆ y) y
  | bt : Root (con .boolElim ⋆ P ⋆ t ⋆ f) (con .yes) t
  | bf : Root (con .boolElim ⋆ P ⋆ t ⋆ f) (con .no) f
  | bt1 : Root (con .boolElim1 ⋆ P ⋆ t ⋆ f) (con .yes) t
  | bf1 : Root (con .boolElim1 ⋆ P ⋆ t ⋆ f) (con .no) f
  | lz : Root (con .listElim ⋆ A ⋆ P ⋆ z ⋆ s) (con .empty ⋆ A') z
  | ls : Root (con .listElim ⋆ A ⋆ P ⋆ z ⋆ s) (con .link ⋆ A' ⋆ x ⋆ xs)
      (s ⋆ x ⋆ xs ⋆ (con .listElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs))
  | lz1 : Root (con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s) (con .empty ⋆ A') z
  | ls1 : Root (con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s) (con .link ⋆ A' ⋆ x ⋆ xs)
      (s ⋆ x ⋆ xs ⋆ (con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs))

theorem Root.unique (h : Root f a r) (k : Root f a s) : r = s := by
  cases h <;> cases k <;> rfl

theorem Root.rename (h : Root f a r) (ρ : Nat → Nat) :
    Root (rename ρ f) (rename ρ a) (rename ρ r) := by
  cases h <;> simp only [Term.rename, rename_inst] <;> constructor

theorem Root.sub (h : Root f a r) (σ : Nat → Term) :
    Root (sub σ f) (sub σ a) (sub σ r) := by
  cases h <;> simp only [Term.sub, sub_inst] <;> constructor

abbrev Defs := Nat → Option Term
def emptyDefs : Defs := fun _ => none

/-- Parallel βιδ. A contraction requires a redex *before* reducing either
    child. This gives parallel reduction a diamond even for raw syntax. -/
inductive Par (D : Defs) : Term → Term → Prop where
  | var : Par D (var i) (var i)
  | con : Par D (con c) (con c)
  | univ : Par D (univ i) (univ i)
  | glob : Par D (glob i) (glob i)
  | delta : D i = some a → Closed a → Par D (glob i) a
  | app : Par D f g → Par D a b → Par D (f ⋆ a) (g ⋆ b)
  | pi : Par D a c → Par D b d → Par D (pi a b) (pi c d)
  | lam : Par D a c → Par D b d → Par D (lam a b) (lam c d)
  | contract : Root f a r → Par D f g → Par D a b → Root g b s → Par D (f ⋆ a) s

variable {D : Defs}

@[refl] theorem Par.refl (a : Term) : Par D a a := by
  induction a <;> constructor! <;> assumption

theorem Par.root (h : Root f a v) : Par D (f ⋆ a) v :=
  .contract h (.refl _) (.refl _) h

theorem Par.rename (h : Par D a b) (ρ : Nat → Nat) :
    Par D (rename ρ a) (rename ρ b) := by
  induction h generalizing ρ with
  | delta e c => rw [c.rename]; exact .delta e c
  | contract r _ _ s i j => exact .contract (r.rename ρ) (i ρ) (j ρ) (s.rename ρ)
  | app _ _ i j => exact .app (i ρ) (j ρ)
  | pi _ _ i j => exact .pi (i ρ) (j _)
  | lam _ _ i j => exact .lam (i ρ) (j _)
  | _ => exact .refl _

theorem Par.sub (h : Par D a b) {σ τ : Nat → Term} (p : ∀ i, Par D (σ i) (τ i)) :
    Par D (sub σ a) (sub τ b) := by
  have lift {s t : Nat → Term} (q : ∀ i, Par D (s i) (t i)) : ∀ i, Par D (up s i) (up t i) := by
    intro i; cases i with
    | zero => exact .var
    | succ i => exact (q i).rename (· + 1)
  induction h generalizing σ τ with
  | var => apply p
  | delta e c => rw [c τ]; exact .delta e c
  | contract r _ _ s i j => exact .contract (r.sub σ) (i p) (j p) (s.sub τ)
  | app _ _ i j => exact .app (i p) (j p)
  | pi _ _ i j => exact .pi (i p) (j (lift p))
  | lam _ _ i j => exact .lam (i p) (j (lift p))
  | _ => exact .refl _

theorem Par.inst (h : Par D a b) (g : Par D u v) : Par D (inst a u) (inst b v) := by
  apply h.sub
  intro i
  cases i with
  | zero => exact g
  | succ => exact .var

/- A partial eliminator and a constructor can only step in their fields.
   This is a structural inversion on Par, with no typing hypotheses. -/
syntax "exposeSpine " ident : tactic
macro_rules
  | `(tactic| exposeSpine $h:ident) =>
    `(tactic|
      cases ($h:ident) <;> first
      | (case' con => skip)
      | (case' app earlier _ => exposeSpine earlier)
      | (case contract bad _ => cases bad))

theorem Root.transport (r : Root f a t) (p : Par D f g) (q : Par D a b) :
    ∃ u, Root g b u ∧ Par D t u := by
  cases r
  case beta =>
    cases p with
    | lam _ hb => exact ⟨_, .beta, hb.inst q⟩
  all_goals
    exposeSpine p
    exposeSpine q
    apply Exists.intro
    apply And.intro
    · constructor
    · repeat' first | assumption | apply Par.con | apply Par.app

theorem Par.diamond (h : Par D a b) (k : Par D a c) :
    ∃ d, Par D b d ∧ Par D c d := by
  induction h generalizing c with
  | var | con | univ => exact ⟨_, k, .refl _⟩
  | glob => exact ⟨_, k, .refl _⟩
  | delta e cl =>
    cases k with
    | glob => exact ⟨_, .refl _, .delta e cl⟩
    | delta e' _ => cases Option.some.inj (e.symm.trans e'); exact ⟨_, .refl _, .refl _⟩
  | pi _ _ i j =>
    cases k with
    | pi p q =>
      obtain ⟨_, r, s⟩ := i p
      obtain ⟨_, t, u⟩ := j q
      exact ⟨_, .pi r t, .pi s u⟩
  | lam _ _ i j =>
    cases k with
    | lam p q =>
      obtain ⟨_, r, s⟩ := i p
      obtain ⟨_, t, u⟩ := j q
      exact ⟨_, .lam r t, .lam s u⟩
  | app h₁ h₂ i j =>
    cases k with
    | app p q =>
      obtain ⟨_, r, s⟩ := i p
      obtain ⟨_, t, u⟩ := j q
      exact ⟨_, .app r t, .app s u⟩
    | contract v p q w =>
      obtain ⟨_, r, s⟩ := i p
      obtain ⟨_, t, u⟩ := j q
      obtain ⟨_, v', _⟩ := v.transport h₁ h₂
      obtain ⟨_, w', e⟩ := w.transport s u
      exact ⟨_, .contract v' r t w', e⟩
  | contract v h₁ h₂ w i j =>
    cases k with
    | app p q =>
      obtain ⟨_, r, s⟩ := i p
      obtain ⟨_, t, u⟩ := j q
      obtain ⟨_, v', _⟩ := v.transport p q
      obtain ⟨_, w', e⟩ := w.transport r t
      exact ⟨_, e, .contract v' s u w'⟩
    | contract _ p q z =>
      obtain ⟨_, r, s⟩ := i p
      obtain ⟨_, t, u⟩ := j q
      obtain ⟨_, w', e⟩ := w.transport r t
      obtain ⟨_, z', e'⟩ := z.transport s u
      cases w'.unique z'
      exact ⟨_, e, e'⟩

end Oath
