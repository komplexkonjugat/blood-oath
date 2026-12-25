import Oath.BIR.Arithmetic
import Oath.BIR.Symbolic

/- Quote the independently reconstructed expression into the checked
   object language. All semantic equations below quantify over substitutions;
   the same reconstruction serves the open entry and the closed witness. -/
namespace Oath.BIR
open Term

inductive Encoding where
  | unsigned (narrow : Nat)
  | compact (narrow : Nat)
  | signed
  deriving DecidableEq

def signedBound := lam N (lessEq ♯0 (glob 45 ⋆ numeral 63))

-- The original unsigned library predates the product slot. Never
-- interpret an unpinned global as multiplication in that environment.
def Encoding.product : Encoding → Term
  | .unsigned _ => productBody
  | _ => glob 127

structure Encoding.supported (enc : Encoding) (D : Defs) : Prop where
  bound : enc = .signed → Red D (glob 194) signedBound
  mul : Red D enc.product productBody

def Encoding.width (enc : Encoding) (n : Nat) : Term :=
  match enc with
  | .unsigned w | .compact w => if n = w+w then plus (numeral w) (numeral w) else numeral n
  | .signed => numeral n

def Encoding.bound (enc : Encoding) (ty : Ty) (a : Term) :=
  if enc = .signed ∧ ty = .i64 then glob 194 ⋆ a
  else lessEq a (glob 45 ⋆ enc.width ty.bits)

def Expr.code (enc : Encoding) (ρ : Nat → Term) : Expr → Term
  | .input i => ρ i
  | .lit n => numeral n
  | .add a b => plus (a.code enc ρ) (b.code enc ρ)
  | .sub a b => glob 62 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .mul a b => enc.product ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .half a => glob 52 ⋆ a.code enc ρ
  | .div a d => glob 78 ⋆ a.code enc ρ ⋆ numeral (d+1)

def Test.code (enc : Encoding) (ρ : Nat → Term) : Test → Term
  | .lit b => boolean b
  | .eq a b => glob 37 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .le a b => lessEq (a.code enc ρ) (b.code enc ρ)
  | .lt a b => below (a.code enc ρ) (b.code enc ρ)
  | .fits t a => enc.bound t (a.code enc ρ)
  | .both a b => glob 16 ⋆ a.code enc ρ ⋆ b.code enc ρ

def Tree.code (enc : Encoding) (ρ : Nat → Term) : Tree → Term
  | .returned a => glob 95 ⋆ a.code enc ρ
  | .denied => glob 96
  | .fault => glob 97
  | .guard c t => glob 99 ⋆ c.code enc ρ ⋆ t.code enc ρ
  | .branch c t f => glob 98 ⋆ c.code enc ρ ⋆ t.code enc ρ ⋆ f.code enc ρ

theorem Expr.sub_code (e : Expr) :
    Term.sub σ (e.code enc ρ) = e.code enc (fun i => Term.sub σ (ρ i)) := by
  have cl : Term.sub σ enc.product = enc.product := by cases enc <;> rfl
  induction e <;> simp only [code,plus,Term.sub,sub_numeral, *]

theorem Encoding.sub_width (enc : Encoding) (n : Nat) : sub σ (enc.width n) = enc.width n := by
  cases enc with
  | signed => exact numeral_closed n σ
  | unsigned w | compact w =>
    simp only [width]
    split
    · simp only [plus,sub,sub_numeral]
    · exact numeral_closed n σ

theorem Test.sub_code (c : Test) :
    sub σ (c.code enc ρ) = c.code enc (fun i => sub σ (ρ i)) := by
  induction c with
  | lit b => cases b <;> rfl
  | fits t a =>
    simp only [code,Encoding.bound]
    split <;> simp only [lessEq,sub,Expr.sub_code,Encoding.sub_width]
  | _ => simp only [code,lessEq,below,sub,Expr.sub_code, *]

theorem Tree.sub_code (t : Tree) :
    sub σ (t.code enc ρ) = t.code enc (fun i => sub σ (ρ i)) := by
  induction t <;> simp only [code,sub,Expr.sub_code,Test.sub_code, *]

def Result.normal : Result → Bool
  | .returned _ => true
  | _ => false

def Result.excluded : Result → Bool
  | .denied => true
  | _ => false

def Result.value : Result → Nat
  | .returned n => n
  | _ => 0

def Result.pack (r : Result) :=
  flags (boolean r.normal) (boolean r.excluded) (numeral r.value)

namespace Library
variable {D : Defs} {enc : Encoding} {r : Result} (L : Library D)
include L

theorem width (enc : Encoding) (n : Nat) : Denotes D (enc.width n) n := by
  cases enc with
  | signed => exact .refl _
  | unsigned w | compact w =>
    simp only [Encoding.width]
    split
    · subst n; exact L.add (.refl _) (.refl _)
    · exact .refl _

theorem bound (e : enc.supported D) (a : Denotes D v n) (ty : Ty) :
    Truth D (enc.bound ty v) (decide (n < 2 ^ ty.bits)) := by
  unfold Encoding.bound
  split
  · rename_i h
    obtain ⟨eq,rfl⟩ := h
    refine (one (e.bound eq) v).conv.trans ?_
    exact L.fits a (bits := 63) (.refl _)
  · exact L.fits a (L.width enc ty.bits)

theorem expr (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i)) (a : Expr) :
    Denotes D (a.code enc ρ) (a.eval x) := by
  induction a with
  | input i => exact h i
  | lit => exact .refl _
  | add _ _ p q => exact L.add p q
  | sub _ _ p q => exact L.sub p q
  | mul _ _ p q => exact L.product e.mul p q
  | half _ p => exact L.half p
  | div _ d p => exact L.quotient p (.refl _) (Nat.succ_pos d)

theorem test (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i)) (c : Test) :
    Truth D (c.code enc ρ) (c.eval x) := by
  induction c with
  | lit => exact .refl _
  | eq a b => exact L.same (L.expr e h a) (L.expr e h b)
  | lt a b => exact L.lt (L.expr e h a) (L.expr e h b)
  | le a b => exact L.le (L.expr e h a) (L.expr e h b)
  | fits t a => exact L.bound e (L.expr e h a) t
  | both _ _ p q => exact L.both p q

theorem branch (h : Truth D c b) (t f : Term) :
    Conv D (glob 98 ⋆ c ⋆ t ⋆ f) (if b then t else f) :=
  (three (L .branch) c t f).conv.trans (L.choose (glob 91) h t f)

theorem tree (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i)) (t : Tree) :
    Conv D (t.code enc ρ) (t.eval x).pack := by
  induction t with
  | returned a => exact (Conv.arg _ (L.expr e h a)).trans (one (L .returned) _).conv
  | denied => exact (L .denied).conv
  | fault => exact (L .fault).conv
  | guard c t ih =>
    rw [Tree.code,Tree.eval]
    refine (two (L .guard) _ _).conv.trans ((L.branch (L.test e h c) (t.code enc ρ) (glob 97)).trans ?_)
    cases c.eval x
    · exact (L .fault).conv
    · exact ih
  | branch c t f ih jh =>
    rw [Tree.code,Tree.eval]
    refine (L.branch (L.test e h c) _ _).trans ?_
    cases c.eval x
    · exact jh
    · exact ih

theorem normal (a : Conv D t r.pack) : Truth D (glob 92 ⋆ t) r.normal :=
  (Conv.arg _ a).trans ((one (L .normal) _).conv.trans (.root .fst))

theorem excluded (a : Conv D t r.pack) : Truth D (glob 93 ⋆ t) r.excluded := by
  have pair : Conv D (proj .second B (andT B N) r.pack)
      (mkPair B N (boolean r.excluded) (numeral r.value)) := .root .snd
  exact (Conv.arg _ a).trans ((one (L .excluded) _).conv.trans
    ((Conv.arg _ pair).trans (.root .fst)))

theorem value (a : Conv D t r.pack) : Denotes D (glob 94 ⋆ t) r.value := by
  have pair : Conv D (proj .second B (andT B N) r.pack)
      (mkPair B N (boolean r.excluded) (numeral r.value)) := .root .snd
  exact (Conv.arg _ a).trans ((one (L .value) _).conv.trans
    ((Conv.arg _ pair).trans (.root .snd)))

end Library
end Oath.BIR
