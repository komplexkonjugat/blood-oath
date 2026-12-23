import Oath.Values

/- A code is a type equipped with its interpretation. The family `U`
   contains only previously constructed universes. In particular no
   inductive-recursive declaration (or impredicative object universe) is
   needed. Codes for a Π quantify over terms realizing its domain. -/
namespace Oath.Model
open Term
abbrev Levels := Nat → Option Pred

inductive Code (D : Defs) (U : Levels) : Term → Pred → Prop where
  | bool : Conv D T (con .bool) → Code D U T (Bit D)
  | nat : Conv D T (con .nat) → Code D U T (Number D)
  | list : Code D U A X → Conv D T (con .list ⋆ A) → Code D U T (Seq D A X)
  | vec : Code D U A X → Conv D T (con .vector ⋆ A ⋆ n) → Code D U T (Vec D A X n)
  | path : Conv D T (con .id ⋆ A ⋆ x ⋆ y) → Code D U T (Path D A x y)
  | sigma : Code D U A X → (∀ x, X x → Code D U (B ⋆ x) (Y x)) →
      Conv D T (con .sigma ⋆ A ⋆ B) → Code D U T (Pair D A B X Y)
  | pi : Code D U A X → (∀ x, X x → Code D U (inst B x) (Y x)) →
      Conv D T (pi A B) → Code D U T (Fn X Y)
  | univ : U i = some X → Conv D T (univ i) → Code D U T X

variable {D : Defs} {U V : Levels} {X Y : Pred}

theorem Code.convert (h : Code D U A X) (p : Conv D A B) : Code D U B X := by
  cases h with
  | bool e => exact .bool (p.symm.trans e)
  | nat e => exact .nat (p.symm.trans e)
  | list a e => exact .list a (p.symm.trans e)
  | vec a e => exact .vec a (p.symm.trans e)
  | path e => exact .path (p.symm.trans e)
  | sigma a b e => exact .sigma a b (p.symm.trans e)
  | pi a b e => exact .pi a b (p.symm.trans e)
  | univ a e => exact .univ a (p.symm.trans e)

theorem Code.stable (h : Code D U A X)
    (p : ∀ ⦃i S⦄, U i = some S → Stable D S) : Stable D X := by
  induction h with
  | bool => exact Bit.stable
  | nat => exact Number.stable
  | list => exact Seq.stable
  | vec => exact Vec.stable
  | path => exact Path.stable
  | sigma => exact Pair.stable
  | pi _ _ _ _ j => exact Fn.stable j
  | univ a => exact p a

theorem Code.lift (h : Code D U A X)
    (p : ∀ ⦃i S⦄, U i = some S → V i = some S) : Code D V A X := by
  induction h with
  | bool e => exact .bool e
  | nat e => exact .nat e
  | list _ e i => exact .list i e
  | vec _ e i => exact .vec i e
  | path e => exact .path e
  | sigma _ _ e i j => exact .sigma i j e
  | pi _ _ e i j => exact .pi i j e
  | univ a e => exact .univ (p a) e

/- Only the matching rigid head survives. For dependent products and
   sums, equality of families is needed on the common domain only. -/
local macro "separateHeads " e:ident " via " eq:ident : tactic =>
  `(tactic|
    (first
     | (rename_i other
        have incompatible := (($e:ident).symm.trans (($eq:ident).trans other)).tagEq rfl rfl
        contradiction)
     | (rename_i other _
        have incompatible := (($e:ident).symm.trans (($eq:ident).trans other)).tagEq rfl rfl
        contradiction)))

theorem Code.coherent (h : Code D U A X) (eq : Conv D A B) (k : Code D U B Y) : X = Y := by
  induction h generalizing B Y with
  | bool e =>
    cases k with
    | bool => rfl
    | _ => separateHeads e via eq
  | nat e =>
    cases k with
    | nat => rfl
    | _ => separateHeads e via eq
  | list _ e i =>
    cases k with
    | list a f =>
      have ea := (e.symm.trans (eq.trans f)).listInj
      cases i ea a
      exact Seq.eq ea
    | _ => separateHeads e via eq
  | vec _ e i =>
    cases k with
    | vec a f =>
      obtain ⟨ea,en⟩ := (e.symm.trans (eq.trans f)).vectorInj
      cases i ea a
      exact Vec.eq ea en
    | _ => separateHeads e via eq
  | path e =>
    cases k with
    | path f =>
      obtain ⟨ea,ex,ey⟩ := (e.symm.trans (eq.trans f)).idInj
      exact Path.eq ea ex ey
    | _ => separateHeads e via eq
  | sigma _ _ e i j =>
    cases k with
    | sigma a b f =>
      obtain ⟨ea,eb⟩ := (e.symm.trans (eq.trans f)).sigmaInj
      cases i ea a
      exact Pair.eq ea eb fun x p => j x p (eb.fn x) (b x p)
    | _ => separateHeads e via eq
  | pi _ _ e i j =>
    cases k with
    | pi a b f =>
      obtain ⟨ea,eb⟩ := (e.symm.trans (eq.trans f)).piInj
      cases i ea a
      exact Fn.eq fun x p => j x p (eb.inst (.refl x)) (b x p)
    | _ => separateHeads e via eq
  | univ a e =>
    cases k with
    | univ b f =>
      cases (e.symm.trans (eq.trans f)).univInj
      exact Option.some.inj (a.symm.trans b)
    | _ => separateHeads e via eq

def IsType (D : Defs) (U : Levels) (A : Term) := ∃ X, Code D U A X

def El (D : Defs) (U : Levels) (A t : Term) := ∃ X, Code D U A X ∧ X t

theorem Code.el (h : Code D U A X) : El D U A = X := by
  funext t
  apply propext
  constructor
  · rintro ⟨_, k, p⟩
    cases h.coherent (.refl _) k
    exact p
  · exact fun p => ⟨_,h,p⟩

theorem IsType.code (h : IsType D U A) : Code D U A (El D U A) := by
  obtain ⟨_,p⟩ := h
  rw [p.el]
  exact p

theorem IsType.stable : Stable D (IsType D U) := by
  rintro a b e ⟨_,p⟩
  exact ⟨_,p.convert e⟩

theorem IsType.pi (a : IsType D U A)
    (b : ∀ x, El D U A x → IsType D U (inst B x)) : IsType D U (pi A B) :=
  ⟨_, .pi (Y := fun x => El D U (inst B x)) a.code (fun x p => (b x p).code) (.refl _)⟩

/-- In `below D n`, `U i` denotes exactly the types built at `i`, for
    `i < n`. Embedding a *code* into a larger construction does not add
    any conversion or cumulativity rule to the typing judgment. -/
def below (D : Defs) : Nat → Levels
  | 0 => fun _ => none
  | n+1 => fun k => if k = n then some (IsType D (below D n)) else below D n k

def levels (D : Defs) : Levels := fun i => some (IsType D (below D i))

theorem below_spec (D : Defs) (n i : Nat) :
    below D n i = if i < n then levels D i else none := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below]
    by_cases h : i = n
    · subst i; simp [levels]
    · simp [h, ih, show (i < n+1) = (i < n) by apply propext; omega]

theorem Code.inLevels (h : Code D (Model.below D i) A X) : Code D (levels D) A X := by
  apply h.lift
  intro j S e
  rw [below_spec] at e
  split at e <;> first | exact e | contradiction

theorem Code.inLarger (h : Code D (Model.below D i) A X) (le : i ≤ j) :
    Code D (Model.below D j) A X := by
  apply h.lift
  intro k S e
  rw [below_spec] at e ⊢
  split at e
  · simpa [show k < j by omega] using e
  · contradiction

theorem Code.absolute (h : Code D (Model.below D i) A X) : El D (levels D) A = X := h.inLevels.el

theorem absolute (a : IsType D (below D i) A) :
    El D (levels D) A = El D (below D i) A := a.code.absolute

end Oath.Model
