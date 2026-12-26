import Oath.BIR.Claims

/- The frozen example additionally uses the nonnegative signed profile,
   transparent binary digits and ordinary natural-number multiplication.
   The little-endian list encodes the exact Horner term, not a primitive
   numeral extension. -/
namespace Oath.BIR
open Term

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

namespace Signed
variable {D : Defs} (l : Signed D)
include l

theorem supported : Encoding.signed.supported D :=
  ⟨fun _ => l.bound,l.mul,l.base.number l.bit0 l.bit1⟩

theorem compact_supported (w : Nat) : (Encoding.compact w).supported D :=
  ⟨by nofun,l.mul,l.base.number l.bit0 l.bit1⟩

theorem digit_denotes (bs : List Bool) : Denotes D (digits bs) (magnitude bs) :=
  l.base.digits l.bit0 l.bit1 bs

theorem product (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (glob 127 ⋆ x ⋆ y) (m*n) := l.base.product l.mul a b

end Signed
end Oath.BIR
