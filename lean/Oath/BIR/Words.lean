import Oath.BIR.Arithmetic
import Oath.BIR.Machine

/- The machine uses Nat's bitwise operators. The checked term instead
   consumes a pair of low bits at each step of a fold over the width.
   Relate the two for arbitrary widths and operands, one bit at a time. -/
namespace Oath.BIR.Words
open Term

def power (w : Term) := S ⋆ (glob 45 ⋆ w)
def narrow (w x : Term) := glob 79 ⋆ x ⋆ power w
def low (x : Term) := glob 37 ⋆ (glob 79 ⋆ x ⋆ numeral 2) ⋆ numeral 1
def high (x : Term) := glob 78 ⋆ x ⋆ numeral 2
def join (useOr : Bool) (x y : Term) :=
  if useOr then glob 11 ⋆ B ⋆ low y ⋆ Y ⋆ low x else glob 16 ⋆ low x ⋆ low y
def digit (b x : Term) := glob 11 ⋆ N ⋆ b ⋆ (S ⋆ plus x x) ⋆ plus x x
def step (useOr : Bool) :=
  lam N (lam (lam N (N ⇒' N ⇒' N) ⋆ ♯0) (lam N (lam N
    (digit (join useOr ♯1 ♯0) (♯2 ⋆ high ♯1 ⋆ high ♯0)))))
def fold (useOr : Bool) (w : Nat) :=
  inductionN (N ⇒' N ⇒' N) (lam N (lam N Z)) (step useOr) (numeral w)

theorem sub_fold : sub σ (fold useOr w) = fold useOr w := by
  cases useOr <;> simp only [fold,inductionN,sub,sub_numeral] <;> rfl

def combine (useOr a b : Bool) := if useOr then a || b else a && b
def bits (useOr : Bool) (w a b : Nat) := (if useOr then a ||| b else a &&& b) % 2^w

theorem bit (op : Bool) (w a b i : Nat) :
    (bits op w a b).testBit i = (decide (i < w) && combine op (a.testBit i) (b.testBit i)) := by
  cases op <;> simp only [bits,combine,ite_true,Bool.false_eq_true,ite_false,
    Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or]

private theorem split (op : Bool) (w a b : Nat) :
    bits op (w+1) a b =
      let n := bits op w (a/2) (b/2)
      if combine op (a.testBit 0) (b.testBit 0) then (n+n).succ else n+n := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit]
  cases i with
  | zero =>
    simp only [Nat.zero_lt_succ,decide_true,Bool.true_and]
    split
    · rename_i h; rw [h,Nat.testBit_zero,decide_eq_true (by omega)]
    · rename_i h; rw [Bool.eq_false_iff.mpr h,Nat.testBit_zero,decide_eq_false (by omega)]
  | succ i =>
    simp only [Nat.testBit_succ,Nat.succ_lt_succ_iff]
    rw [← bit]
    congr 1
    split <;> omega

variable {D : Defs} (L : Library D)
include L

theorem power_denotes (a : Denotes D x m) : Denotes D (power x) (2^m) := by
  have e : (2^m-1).succ = 2^m := by have := Nat.two_pow_pos m; omega
  rw [← e]
  exact .arg S (L.capacity a)

theorem narrow_denotes (a : Denotes D x m) (w : Nat) :
    Denotes D (narrow (numeral w) x) (m % 2^w) :=
  L.remainder a (power_denotes L (.refl _)) (Nat.two_pow_pos w)

private theorem low_denotes (a : Denotes D x m) : Truth D (low x) (m.testBit 0) := by
  rw [Nat.testBit_zero]
  exact L.same (L.remainder a (.refl _) (by decide : 0 < 2)) (.refl _)

private theorem join_denotes (op : Bool) (a : Denotes D x m) (b : Denotes D y n) :
    Truth D (join op x y) (combine op (m.testBit 0) (n.testBit 0)) := by
  cases op
  · exact L.both (low_denotes L a) (low_denotes L b)
  · refine (L.choose B (low_denotes L b) Y (low x)).trans ?_
    simp only [combine,ite_true]
    cases n.testBit 0
    · simpa only [Bool.or_false,Bool.false_eq_true,ite_false] using low_denotes L a
    · simp only [Bool.or_true,ite_true]; exact .refl _

private theorem digit_denotes (c : Truth D t b) (a : Denotes D x m) :
    Denotes D (digit t x) (if b then (m+m).succ else m+m) := by
  refine (L.choose N c _ _).trans ?_
  split
  · exact .arg S (L.add a a)
  · exact L.add a a

theorem fold_denotes (op : Bool) (w : Nat) (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (fold op w ⋆ x ⋆ y) (bits op w m n) := by
  induction w generalizing x y m n with
  | zero =>
    rw [show bits op 0 m n = 0 by simp [bits,Nat.mod_one]]
    exact (((Conv.root .nz).fn x).fn y).trans (two (Red.refl (a := lam N (lam N Z))) x y).conv
  | succ w ih =>
    let tail := fold op w
    have unroll : Conv D (fold op (w+1) ⋆ x ⋆ y)
        (digit (join op x y) (tail ⋆ high x ⋆ high y)) := by
      refine (((Conv.root .ns).fn x).fn y).trans ?_
      cases op <;> exact (four (Red.refl (a := step _)) (numeral w) tail x y).conv
    rw [split]
    exact unroll.trans (digit_denotes L (join_denotes L op a b)
      (ih (L.quotient a (.refl _) (by decide : 0 < 2)) (L.quotient b (.refl _) (by decide : 0 < 2))))

omit L in
theorem mask_test (x k w : Nat) (h : k < w) :
    bits false w x ((1 <<< k) % 2^w) = 0 ↔ x.testBit k = false := by
  constructor
  · intro e
    have v := congrArg (fun n => n.testBit k) e
    simpa [bit,combine,Nat.one_shiftLeft,Nat.testBit_two_pow,h] using v
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases same : k = i
    · subst i; simp [bit,combine,e]
    · simp [bit,combine,Nat.one_shiftLeft,same]

omit L in
theorem store_bit (data : Nat → Nat) (byte k addr i : Nat) (hi : i < 8) :
    (storeByte data byte (bits true 8 (data byte) ((1 <<< k) % 2^8)) addr).testBit i =
      if addr = byte ∧ i = k then true else (data addr).testBit i := by
  by_cases hit : addr = byte
  · subst addr
    rw [load_store_same,bit,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
    by_cases pos : i = k
    · subst k; simp [combine,hi]
    · simp [combine,hi,pos,Ne.symm pos]
  · simp [hit,load_store_other data byte _ addr hit]

end Oath.BIR.Words
