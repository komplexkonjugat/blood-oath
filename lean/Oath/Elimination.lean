import Oath.Semantics

/- Semantic induction for each recursive family and case analysis for
   Bool. The motive may depend on the precise scrutinee. In the vector
   case both indices must be transported. -/
namespace Oath.Model
open Term
variable {D : Defs}

theorem boolCases (yes : Root (con c ⋆ P ⋆ t ⋆ f) (con .yes) t)
    (no : Root (con c ⋆ P ⋆ t ⋆ f) (con .no) f)
    (a : Has D t (P ⋆ con .yes)) (b : Has D f (P ⋆ con .no)) (v : Bit D x) :
    Has D (con c ⋆ P ⋆ t ⋆ f ⋆ x) (P ⋆ x) := by
  rcases v with e | e
  · exact (a.cast (.arg P e.symm)).change ((Conv.arg _ e).trans (.root yes)).symm
  · exact (b.cast (.arg P e.symm)).change ((Conv.arg _ e).trans (.root no)).symm

theorem numberInduction (base : Has D z (P ⋆ con .zero))
    (step : ∀ n r, Has D n (con .nat) → Has D r (P ⋆ n) →
      Has D (s ⋆ n ⋆ r) (P ⋆ (con .succ ⋆ n))) (v : Number D x) :
    Has D (con .natElim ⋆ P ⋆ z ⋆ s ⋆ x) (P ⋆ x) := by
  induction v with
  | zero e =>
    exact (base.cast (.arg P e.symm)).change ((Conv.arg _ e).trans (.root .nz)).symm
  | succ k e ih =>
    have h := step _ _ (.ofNat k) ih
    exact (h.cast (.arg P e.symm)).change ((Conv.arg _ e).trans (.root .ns)).symm

theorem seqInduction (nil : Root (con c ⋆ A ⋆ P ⋆ z ⋆ s) (con .empty ⋆ A) z)
    (cons : ∀ x xs, Root (con c ⋆ A ⋆ P ⋆ z ⋆ s) (con .link ⋆ A ⋆ x ⋆ xs)
      (s ⋆ x ⋆ xs ⋆ (con c ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs)))
    (a : Form D A) (base : Has D z (P ⋆ (con .empty ⋆ A)))
    (step : ∀ x xs r, Has D x A → Has D xs (con .list ⋆ A) → Has D r (P ⋆ xs) →
      Has D (s ⋆ x ⋆ xs ⋆ r) (P ⋆ (con .link ⋆ A ⋆ x ⋆ xs)))
    (v : Seq D A (fun x => Has D x A) ys) :
    Has D (con c ⋆ A ⋆ P ⋆ z ⋆ s ⋆ ys) (P ⋆ ys) := by
  induction v with
  | empty e =>
    exact (base.cast (.arg P e.symm)).change ((Conv.arg _ e).trans (.root nil)).symm
  | link x tail e ih =>
    have h := step _ _ _ x (.ofCode (seqCode a) tail) ih
    exact (h.cast (.arg P e.symm)).change ((Conv.arg _ e).trans (.root (cons _ _))).symm

theorem vecInduction (a : Form D A) (base : Has D z (P ⋆ con .zero ⋆ (con .nil ⋆ A)))
    (step : ∀ k x xs r, Has D k (con .nat) → Has D x A → Has D xs (con .vector ⋆ A ⋆ k) →
      Has D r (P ⋆ k ⋆ xs) →
      Has D (s ⋆ k ⋆ x ⋆ xs ⋆ r) (P ⋆ (con .succ ⋆ k) ⋆ (con .cons ⋆ A ⋆ k ⋆ x ⋆ xs)))
    (v : Vec D A (fun x => Has D x A) n ys) :
    Has D (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ n ⋆ ys) (P ⋆ n ⋆ ys) := by
  induction v with
  | nil i e =>
    have h := base.cast ((Conv.arg P i.symm).app e.symm)
    exact h.change ((Conv.arg _ e).trans (.root .vz)).symm
  | cons k x tail i e ih =>
    have p := step _ _ _ _ (.ofNat k) x (.ofCode (vecCode a) tail) ih
    have h := p.cast ((Conv.arg P i.symm).app e.symm)
    exact h.change ((Conv.arg _ e).trans (.root .vs)).symm

theorem pathInduction (base : Has D d (P ⋆ x ⋆ (con .refl ⋆ A ⋆ x))) (v : Path D A x y p) :
    Has D (con .idElim ⋆ A ⋆ x ⋆ P ⋆ d ⋆ y ⋆ p) (P ⋆ y ⋆ p) := by
  have h := base.cast ((Conv.arg P v.1).app v.2.symm)
  exact h.change ((Conv.arg _ v.2).trans (.root .j)).symm

end Oath.Model
