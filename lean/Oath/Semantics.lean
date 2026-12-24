import Oath.Universe

/- The (unbounded) union of the semantic levels lets the interpretation of
   an open term use any finite universe. Formation of an actual object type
   in U i still requires a code in the strictly stratified `below D i`. -/
namespace Oath.Model
open Term
variable {D : Defs} {X : Pred}

def Form (D : Defs) := IsType D (levels D)
def Has (D : Defs) (t A : Term) := El D (levels D) A t

theorem Has.form (h : Has D t A) : Form D A := by
  obtain ⟨_,k,_⟩ := h
  exact ⟨_,k⟩

theorem Has.read (h : Has D t A) (p : Code D (levels D) A X) : X t := by
  rw [← p.el]
  exact h

theorem Has.ofCode (p : Code D (levels D) A X) (h : X t) : Has D t A := ⟨_,p,h⟩

theorem Has.cast (h : Has D t A) (e : Conv D A B) : Has D t B := by
  obtain ⟨_,k,v⟩ := h
  exact ⟨_,k.convert e,v⟩

theorem Has.change (h : Has D t A) (e : Conv D t u) : Has D u A := by
  obtain ⟨_,k,v⟩ := h
  refine ⟨_,k,k.stable ?_ e v⟩
  intro i S p
  simp [levels] at p
  subst S
  exact IsType.stable

theorem universeCode : Code D (levels D) (univ i) (IsType D (below D i)) :=
  .univ rfl (.refl _)

theorem Has.decode (h : Has D A (univ i)) : IsType D (below D i) A := h.read universeCode

theorem Has.encode (h : IsType D (below D i) A) : Has D A (univ i) :=
  ofCode universeCode h

theorem Has.type (h : Has D A (univ i)) : Form D A := ⟨_,h.decode.code.inLevels⟩

theorem Form.universe : Form D (univ i) := ⟨_,universeCode⟩
theorem Form.natural : Form D (con .nat) := ⟨_,.nat (.refl _)⟩
theorem Form.boolean : Form D (con .bool) := ⟨_,.bool (.refl _)⟩
theorem Form.path : Form D (con .id ⋆ A ⋆ x ⋆ y) := ⟨_,.path (.refl _)⟩

theorem Has.universe : Has D (univ i) (univ (i+1)) := by
  apply encode
  refine ⟨_,.univ (i := i) (X := IsType D (below D i)) ?_ (.refl _)⟩
  simp [below]

theorem Has.product (a : Has D A (univ i))
    (b : ∀ x, Has D x A → Has D (inst B x) (univ j)) :
    Has D (pi A B) (univ (max i j)) := by
  apply encode
  have da : IsType D (below D (max i j)) A := ⟨_,a.decode.code.inLarger (Nat.le_max_left _ _)⟩
  apply IsType.pi da
  intro x p
  rw [← absolute da] at p
  exact ⟨_,(b x p).decode.code.inLarger (Nat.le_max_right _ _)⟩

theorem Has.introPi (a : Form D A)
    (b : ∀ x, Has D x A → Has D (f ⋆ x) (inst B x)) : Has D f (pi A B) :=
  ⟨_, .pi (Y := fun x => El D (levels D) (inst B x)) (IsType.code a)
    (fun x p => IsType.code (b x p).form) (.refl _), b⟩

theorem Has.applyPi (h : Has D f (pi A B)) (p : Has D x A) : Has D (f ⋆ x) (inst B x) := by
  obtain ⟨_,k,v⟩ := h
  cases k with
  | pi a b e =>
    obtain ⟨u,w⟩ := e.piInj
    have q := (p.cast u).read a
    exact (ofCode (b x q) (v x q)).cast (w.symm.inst (.refl _))
  | _ =>
    first
    | (rename_i e; have bad := e.tagEq rfl rfl; contradiction)
    | (rename_i e _; have bad := e.tagEq rfl rfl; contradiction)

/- These three lemmas allow proofs about fixed signatures to stay in
   simultaneous-substitution form all the way through a telescope. -/
theorem Has.bind (a : Form D (sub σ A))
    (b : ∀ x, Has D x (sub σ A) → Has D (f ⋆ x) (sub (push x σ) B)) :
    Has D f (sub σ (pi A B)) := by
  rw [sub]
  apply introPi a
  intro x p
  rw [inst_up]
  exact b x p

theorem Form.bind (a : Form D (sub σ A))
    (b : ∀ x, Has D x (sub σ A) → Form D (sub (push x σ) B)) :
    Form D (sub σ (pi A B)) := by
  rw [sub]
  apply IsType.pi a
  intro x p
  rw [inst_up]
  exact b x p

theorem Has.ap (h : Has D f (sub σ (pi A B))) (p : Has D x (sub σ A)) :
    Has D (f ⋆ x) (sub (push x σ) B) := by
  rw [sub] at h
  have k := h.applyPi p
  rw [inst_up] at k
  exact k

theorem Has.ofNat (h : Number D n) : Has D n (con .nat) := ofCode (.nat (.refl _)) h
theorem Has.ofBool (h : Bit D b) : Has D b (con .bool) := ofCode (.bool (.refl _)) h
theorem Has.ofPath (h : Path D A x y t) : Has D t (con .id ⋆ A ⋆ x ⋆ y) :=
  ofCode (.path (.refl _)) h
theorem Has.number (h : Has D n (con .nat)) : Number D n := h.read (.nat (.refl _))
theorem Has.bit (h : Has D b (con .bool)) : Bit D b := h.read (.bool (.refl _))
theorem Has.path (h : Has D t (con .id ⋆ A ⋆ x ⋆ y)) : Path D A x y t :=
  h.read (.path (.refl _))

theorem Form.sequence (a : Form D A) : Form D (con .list ⋆ A) :=
  ⟨_,.list (IsType.code a) (.refl _)⟩
theorem Form.vector (a : Form D A) : Form D (con .vector ⋆ A ⋆ n) :=
  ⟨_,.vec (IsType.code a) (.refl _)⟩

theorem seqCode (a : Form D A) :
    Code D (levels D) (con .list ⋆ A) (Seq D A (fun x => Has D x A)) :=
  .list (IsType.code a) (.refl _)

theorem vecCode (a : Form D A) :
    Code D (levels D) (con .vector ⋆ A ⋆ n) (Vec D A (fun x => Has D x A) n) :=
  .vec (IsType.code a) (.refl _)

theorem pairCode (a : Form D A) (b : ∀ x, Has D x A → Form D (B ⋆ x)) :
    Code D (levels D) (con .sigma ⋆ A ⋆ B)
      (Pair D A B (fun x => Has D x A) (fun x y => Has D y (B ⋆ x))) :=
  .sigma (IsType.code a) (fun x p => IsType.code (b x p)) (.refl _)

end Oath.Model
