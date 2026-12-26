import Oath.BIR.Arithmetic

/- Report and Library use the same transparent Horner encoding above
   64. Its meaning follows from the actual checked bit definitions. -/
namespace Oath.BIR
open Term

def doubleBody := lam N (plus ♯0 ♯0)
def oddBody := lam N (S ⋆ (glob 125 ⋆ ♯0))

def digits : List Bool → Term
  | [] => Z
  | b::bs => glob (if b then 126 else 125) ⋆ digits bs

def magnitude : List Bool → Nat
  | [] => 0
  | b::bs => let tail := magnitude bs; tail + tail + b.toNat

def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, n => if n = 0 then [] else (n%2 == 1) :: bits k (n/2)

theorem bits_value (h : n ≤ k) : magnitude (bits k n) = n := by
  induction k generalizing n with
  | zero => exact (Nat.eq_zero_of_le_zero h).symm
  | succ k ih =>
    rw [bits]
    split
    · subst n; rfl
    · simp only [magnitude,ih (show n/2 ≤ k by omega),Bool.toNat]
      cases v : (n%2 == 1) <;> simp at v ⊢ <;> omega

def compact (n : Nat) := if n ≤ 64 then numeral n else digits (bits n n)

theorem sub_compact (n : Nat) : sub σ (compact n) = compact n := by
  have h (bs) : sub σ (digits bs) = digits bs := by
    induction bs <;> simp only [digits,sub,Z, *]
  unfold compact
  split <;> first | apply h | apply sub_numeral

theorem Library.digits (L : Library D) (even : Red D (glob 125) doubleBody)
    (odd : Red D (glob 126) oddBody) (bs : List Bool) :
    Denotes D (digits bs) (magnitude bs) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    have twice : Denotes D (glob 125 ⋆ BIR.digits bs) (magnitude bs + magnitude bs) :=
      (one even _).conv.trans (L.add ih ih)
    cases b
    · exact twice
    · exact (one odd _).conv.trans (.arg S twice)

theorem Library.number (L : Library D) (even : Red D (glob 125) doubleBody)
    (odd : Red D (glob 126) oddBody) (n : Nat) : Denotes D (compact n) n := by
  unfold compact
  split
  · exact .refl _
  · simpa only [bits_value (Nat.le_refl n)] using L.digits even odd (bits n n)

end Oath.BIR
