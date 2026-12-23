import Oath.Conversion

/- A unary logical relation on raw terms. Its canonical forms are closed
   under conversion, including on the ignored parameters of constructors.
   Recursive data are finite here; the proofs of the eliminators recurse
   on *these derivations*, without assuming termination of an evaluator. -/
namespace Oath.Model
open Term
abbrev Pred := Term → Prop

def Stable (D : Defs) (X : Pred) := ∀ ⦃a b⦄, Conv D a b → X a → X b

def Bit (D : Defs) (b : Term) := Conv D b (con .yes) ∨ Conv D b (con .no)

inductive Number (D : Defs) : Pred where
  | zero : Conv D t (con .zero) → Number D t
  | succ : Number D n → Conv D t (con .succ ⋆ n) → Number D t

inductive Seq (D : Defs) (A : Term) (X : Pred) : Pred where
  | empty : Conv D t (con .empty ⋆ A) → Seq D A X t
  | link : X x → Seq D A X xs → Conv D t (con .link ⋆ A ⋆ x ⋆ xs) → Seq D A X t

inductive Vec (D : Defs) (A : Term) (X : Pred) : Term → Pred where
  | nil : Conv D n (con .zero) → Conv D t (con .nil ⋆ A) → Vec D A X n t
  | cons : Number D k → X x → Vec D A X k xs → Conv D n (con .succ ⋆ k) →
      Conv D t (con .cons ⋆ A ⋆ k ⋆ x ⋆ xs) → Vec D A X n t

def Path (D : Defs) (A x y t : Term) :=
  Conv D x y ∧ Conv D t (con .refl ⋆ A ⋆ x)

def Pair (D : Defs) (A B : Term) (X : Pred) (Y : Term → Pred) (t : Term) :=
  ∃ x y, X x ∧ Y x y ∧ Conv D t (con .pair ⋆ A ⋆ B ⋆ x ⋆ y)

def Fn (X : Pred) (Y : Term → Pred) (f : Term) := ∀ x, X x → Y x (f ⋆ x)

variable {D : Defs} {X : Pred} {Y Z : Term → Pred}

theorem Bit.stable : Stable D (Bit D) := by
  intro a b e v
  exact v.imp e.symm.trans e.symm.trans

theorem Number.stable : Stable D (Number D) := by
  intro a b e v
  cases v with
  | zero r => exact .zero (e.symm.trans r)
  | succ p r => exact .succ p (e.symm.trans r)

theorem Seq.stable : Stable D (Seq D A X) := by
  intro a b e v
  cases v with
  | empty r => exact .empty (e.symm.trans r)
  | link p q r => exact .link p q (e.symm.trans r)

theorem Vec.stable : Stable D (Vec D A X n) := by
  intro a b e v
  cases v with
  | nil p r => exact .nil p (e.symm.trans r)
  | cons k p q s r => exact .cons k p q s (e.symm.trans r)

theorem Path.stable : Stable D (Path D A x y) :=
  fun _ _ e v => ⟨v.1, e.symm.trans v.2⟩

theorem Pair.stable : Stable D (Pair D A B X Y) := by
  rintro a b e ⟨x,y,p,q,r⟩
  exact ⟨x,y,p,q,e.symm.trans r⟩

theorem Fn.stable (h : ∀ x, X x → Stable D (Y x)) : Stable D (Fn X Y) :=
  fun _ _ e v x p => h x p (e.fn x) (v x p)

theorem Seq.change (e : Conv D A B) (h : Seq D A X t) : Seq D B X t := by
  induction h with
  | empty r => exact .empty (r.trans (.arg _ e))
  | link p _ r ih => exact .link p ih (r.trans (((Conv.arg _ e).fn _).fn _))

theorem Seq.eq (e : Conv D A B) : Seq D A X = Seq D B X :=
  funext fun _ => propext ⟨change e, change e.symm⟩

theorem Vec.change (e : Conv D A B) (i : Conv D n m) (h : Vec D A X n t) : Vec D B X m t := by
  induction h generalizing m with
  | nil p r => exact .nil (i.symm.trans p) (r.trans (.arg _ e))
  | cons k p _ s r ih =>
    exact .cons k p (ih (.refl _)) (i.symm.trans s) (r.trans ((((Conv.arg _ e).fn _).fn _).fn _))

theorem Vec.eq (e : Conv D A B) (i : Conv D n m) : Vec D A X n = Vec D B X m :=
  funext fun _ => propext ⟨change e i, change e.symm i.symm⟩

theorem Path.change (a : Conv D A B) (p : Conv D x u) (q : Conv D y v) (h : Path D A x y t) :
    Path D B u v t :=
  ⟨p.symm.trans (h.1.trans q), h.2.trans ((Conv.arg _ a).app p)⟩

theorem Path.eq (a : Conv D A B) (p : Conv D x u) (q : Conv D y v) :
    Path D A x y = Path D B u v :=
  funext fun _ => propext ⟨change a p q, change a.symm p.symm q.symm⟩

theorem Pair.change (a : Conv D A A') (b : Conv D B B') (fib : ∀ x, X x → Y x = Z x)
    (h : Pair D A B X Y t) : Pair D A' B' X Z t := by
  obtain ⟨x,y,p,q,r⟩ := h
  exact ⟨x,y,p,(fib x p) ▸ q,r.trans ((((Conv.arg _ a).app b).fn x).fn y)⟩

theorem Pair.eq (a : Conv D A A') (b : Conv D B B') (fib : ∀ x, X x → Y x = Z x) :
    Pair D A B X Y = Pair D A' B' X Z :=
  funext fun _ => propext ⟨change a b fib, change a.symm b.symm fun x h => (fib x h).symm⟩

theorem Fn.eq (fib : ∀ x, X x → Y x = Z x) : Fn X Y = Fn X Z := by
  funext f
  apply propext
  exact ⟨fun h x p => (fib x p) ▸ h x p, fun h x p => (fib x p).symm ▸ h x p⟩

end Oath.Model
