import Oath.BIR.Claims

/- The frozen example additionally uses the nonnegative signed profile,
   transparent binary digits and ordinary natural-number multiplication.
   The little-endian list encodes the exact Horner term, not a primitive
   numeral extension. -/
namespace Oath.BIR
open Term

def doubleBody := lam N (plus ♯0 ♯0)
def oddBody := lam N (S ⋆ (glob 125 ⋆ ♯0))

def signedPins (m : Module) :=
  decide (definitionAt m 125 = some doubleBody ∧ definitionAt m 126 = some oddBody ∧
    definitionAt m 127 = some productBody ∧ definitionAt m 194 = some signedBound ∧
    definitionAt m 198 = some onDomainBody)

structure Signed (D : Defs) : Prop where
  base : Library D
  bit0 : Red D (glob 125) doubleBody
  bit1 : Red D (glob 126) oddBody
  mul : Red D (glob 127) productBody
  bound : Red D (glob 194) signedBound
  onDomain : Red D (glob 198) onDomainBody

theorem signed_of_checked (h : Derives [] m ps E) (l : Library (Model.interpretation E))
    (pins : signedPins m = true) : Signed (Model.interpretation E) := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true pins
  exact ⟨l,checked_def h a,checked_def h b,checked_def h c,checked_def h d,checked_def h e⟩

def digits : List Bool → Term
  | [] => Z
  | b::bs => glob (if b then 126 else 125) ⋆ digits bs

def magnitude : List Bool → Nat
  | [] => 0
  | b::bs => let tail := magnitude bs; tail + tail + b.toNat

namespace Signed
variable {D : Defs} (l : Signed D)
include l

theorem supported : Encoding.signed.supported D := ⟨fun _ => l.bound,l.mul⟩

theorem digit_denotes (bs : List Bool) : Denotes D (digits bs) (magnitude bs) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    have twice : Denotes D (glob 125 ⋆ digits bs) (magnitude bs + magnitude bs) :=
      (one l.bit0 _).conv.trans (l.base.add ih ih)
    cases b
    · exact twice
    · exact (one l.bit1 _).conv.trans (.arg S twice)

theorem product (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (glob 127 ⋆ x ⋆ y) (m*n) := l.base.product l.mul a b

end Signed
end Oath.BIR
