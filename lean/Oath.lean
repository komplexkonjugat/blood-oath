import Oath.Consistency
import Oath.Module

namespace Oath

theorem checkModule_consistent (fuel : Nat) (m : Module) (proofs : List Terms)
    (ok : checkModule fuel m proofs = true) :
    ∃ E, Derives [] m proofs E ∧ Consistent E := by
  obtain ⟨_,E,h⟩ := checkModule_sound fuel m proofs ok
  exact ⟨E,h,module_consistency (h.valid .start)⟩

end Oath
