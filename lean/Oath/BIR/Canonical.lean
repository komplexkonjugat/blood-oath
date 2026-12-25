import Oath.BIR.Library

/- Read the model at ground types. A Path between canonical naturals or
   booleans implies actual equality, with no bound on normalization. -/
namespace Oath.BIR
open Term Model
variable {D : Defs}

abbrev Denotes (D : Defs) (a : Term) (n : Nat) := Conv D a (numeral n)
abbrev Truth (D : Defs) (b : Term) (v : Bool) := Conv D b (boolean v)

theorem numeral_closed (n : Nat) : Closed (numeral n) := by
  intro σ
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral,sub,ih]

theorem sub_numeral (n : Nat) (σ : Nat → Term) : sub σ (numeral n) = numeral n :=
  numeral_closed n σ

theorem numeral_has (D : Defs) (n : Nat) : Has D (numeral n) N := by
  induction n with
  | zero => exact .ofNat (.zero (.refl _))
  | succ n ih => exact .ofNat (.succ ih.number (.refl _))

theorem canonical_number (h : Number D t) : ∃ n, Denotes D t n := by
  induction h with
  | zero e => exact ⟨0,e⟩
  | succ _ e ih =>
    obtain ⟨n,v⟩ := ih
    exact ⟨n+1,e.trans (.arg S v)⟩

theorem canonical_bit (h : Bit D t) : ∃ b, Truth D t b := by
  rcases h with e|e
  · exact ⟨true,e⟩
  · exact ⟨false,e⟩

theorem numeral_injective {m n} (e : Conv D (numeral m) (numeral n)) : m = n := by
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ => have bad := e.tagEq rfl rfl; contradiction
  | succ m ih => cases n with
    | zero => have bad := e.tagEq rfl rfl; contradiction
    | succ n =>
      rw [numeral,numeral] at e
      exact congrArg Nat.succ (ih (e.appInj rfl rfl).2)

theorem boolean_injective {b c} (e : Conv D (boolean b) (boolean c)) : b = c := by
  cases b <;> cases c <;> first | rfl | exact False.elim e.boolNe | exact False.elim e.symm.boolNe

theorem path_number (p : Has D t (ident N a b)) (x : Denotes D a m) (y : Denotes D b n) :
    m = n := numeral_injective (x.symm.trans (p.path.1.trans y))

theorem path_bit (p : Has D t (ident B a b)) (x : Truth D a v) (y : Truth D b w) :
    v = w := boolean_injective (x.symm.trans (p.path.1.trans y))

-- Invert the sigma code actually present in Has. In particular, we do
-- not need to assume formation of either component of a checked claim.
theorem canonical_pair (h : Has D t (con .sigma ⋆ A ⋆ P)) :
    ∃ x y, Has D x A ∧ Has D y (P ⋆ x) ∧ Conv D t (con .pair ⋆ A ⋆ P ⋆ x ⋆ y) := by
  obtain ⟨_,code,v⟩ := h
  cases code with
  | sigma a b e =>
    obtain ⟨x,y,hx,hy,c⟩ := v
    obtain ⟨u,w⟩ := e.sigmaInj
    exact ⟨x,y,(Has.ofCode a hx).cast u.symm,(Has.ofCode (b x hx) hy).cast (w.symm.fn x),
      c.trans ((((Conv.arg _ u.symm).app w.symm).fn x).fn y)⟩
  | _ =>
    first
    | (rename_i e; have bad := e.tagEq rfl rfl; contradiction)
    | (rename_i e _; have bad := e.tagEq rfl rfl; contradiction)

namespace Library
variable (L : Library D)
include L

theorem split_and (h : Has D t (andT A P)) : ∃ x y, Has D x A ∧ Has D y P := by
  have e : Conv D (andT A P) (con .sigma ⋆ A ⋆ lam A (shift 1 P)) :=
    (two (L .and) A P).conv
  obtain ⟨x,y,hx,hy,_⟩ := canonical_pair (h.cast e)
  have eq : Conv D (lam A (shift 1 P) ⋆ x) (inst (shift 1 P) x) := .root .beta
  rw [inst_shift] at eq
  exact ⟨x,y,hx,hy.cast eq⟩

theorem holds_intro (c : Truth D a true) : Has D (con .refl ⋆ B ⋆ a) (holdsT a) := by
  have t : Has D (con .refl ⋆ B ⋆ a) (ident B a Y) :=
    .ofPath ⟨c,.refl _⟩
  exact t.cast (one (L .holds) a).conv.symm

theorem holds_elim (h : Has D t (holdsT a)) (c : Truth D a b) : b = true :=
  path_bit (h.cast (one (L .holds) a).conv) c (.refl _)

end Library
end Oath.BIR
