import Oath.BIR.Denotation

/- Eliminate the checked propositions using the logical relation. The
   proof of Correct supplies *both* directions of the domain boundary.
   OnDomain deliberately supplies no fact for out-of-domain runs. -/
namespace Oath.BIR
open Term Model

def onDomainBody := lam B (lam (N ⇒' univ 0) (lam (glob 91)
  (holdsT ♯2 ⇒' andT (holdsT (glob 92 ⋆ ♯1)) (♯2 ⋆ (glob 94 ⋆ ♯1)))))

def Mean (x y r : Nat) :=
  x ≤ r ∧ r < y ∧ r = (x+y)/2 ∧ r+r ≤ x+y ∧ x+y < r+r+2

private theorem implication (h : Has D f (A ⇒' shift 1 P)) (a : Has D x A) :
    Has D (f ⋆ x) P := by simpa only [inst_shift] using h.applyPi a

namespace Library
variable {D : Defs} {r : Result} (L : Library D)
include L

theorem admitted (h : Has D t (glob 101 ⋆ d ⋆ run)) (dom : Truth D d b)
    (eq : Conv D run r.pack) : b = true ∧ r.normal = true := by
  have pair : Has D t (andT (holdsT d) (holdsT (glob 92 ⋆ run))) :=
    h.cast (two (L .admitted) d run).conv
  obtain ⟨_,_,a,p⟩ := L.split_and pair
  exact ⟨L.holds_elim a dom,L.holds_elim p (L.normal eq)⟩

theorem total (h : Has D t (glob 100 ⋆ d ⋆ run)) (dom : Truth D d b)
    (eq : Conv D run r.pack) : r.normal = b ∧ r.excluded = !b := by
  have pair : Has D t (andT (ident B (glob 92 ⋆ run) d)
      (ident B (glob 93 ⋆ run) (glob 82 ⋆ d))) := h.cast (two (L .total) d run).conv
  obtain ⟨_,_,a,p⟩ := L.split_and pair
  exact ⟨path_bit a (L.normal eq) dom,path_bit p (L.excluded eq) (L.neg dom)⟩

theorem correct (h : Has D t (glob 105 ⋆ d ⋆ post ⋆ run)) (dom : Truth D d b)
    (eq : Conv D run r.pack) :
    r.normal = b ∧ r.excluded = !b ∧
      (b = true → ∃ p, Has D p (post ⋆ numeral r.value)) := by
  have pair : Has D t (andT (glob 100 ⋆ d ⋆ run)
      (holdsT d ⇒' shift 1 (post ⋆ (glob 94 ⋆ run)))) :=
    h.cast (three (L .correct) d post run).conv
  obtain ⟨_,_,a,p⟩ := L.split_and pair
  obtain ⟨n,e⟩ := L.total a dom eq
  refine ⟨n,e,?_⟩
  rintro rfl
  exact ⟨_,(implication p (L.holds_intro dom)).cast (.arg post (L.value eq))⟩

theorem onDomain (pin : Red D (glob 198) onDomainBody)
    (h : Has D t (glob 198 ⋆ d ⋆ post ⋆ run)) (dom : Truth D d true)
    (eq : Conv D run r.pack) : r.normal = true ∧ ∃ p, Has D p (post ⋆ numeral r.value) := by
  have f : Has D t (holdsT d ⇒' shift 1
      (andT (holdsT (glob 92 ⋆ run)) (post ⋆ (glob 94 ⋆ run)))) :=
    h.cast (three pin d post run).conv
  obtain ⟨_,_,a,p⟩ := L.split_and (implication f (L.holds_intro dom))
  exact ⟨L.holds_elim a (L.normal eq),_,p.cast (.arg post (L.value eq))⟩

theorem le_elim (h : Has D t (glob 23 ⋆ a ⋆ b)) (x : Denotes D a i) (y : Denotes D b j) :
    i ≤ j :=
  of_decide_eq_true (L.holds_elim (h.cast (two (L .leType) a b).conv) (L.le x y))

theorem lt_elim (h : Has D t (glob 24 ⋆ a ⋆ b)) (x : Denotes D a i) (y : Denotes D b j) :
    i < j :=
  of_decide_eq_true (L.holds_elim (h.cast (two (L .ltType) a b).conv) (L.lt x y))

theorem mean (h : Has D t (glob 108 ⋆ a ⋆ b ⋆ c))
    (x : Denotes D a i) (y : Denotes D b j) (z : Denotes D c k) : Mean i j k := by
  have pair : Has D t (andT (andT (glob 23 ⋆ a ⋆ c) (glob 24 ⋆ c ⋆ b))
      (andT (ident N c (glob 52 ⋆ plus a b))
        (andT (glob 23 ⋆ (glob 56 ⋆ c) ⋆ plus a b)
          (glob 24 ⋆ plus a b ⋆ (S ⋆ (S ⋆ (glob 56 ⋆ c))))))) :=
    h.cast (three (L .mean) a b c).conv
  obtain ⟨_,_,bounds,rest⟩ := L.split_and pair
  obtain ⟨_,_,lo,hi⟩ := L.split_and bounds
  obtain ⟨_,_,equal,inequalities⟩ := L.split_and rest
  obtain ⟨_,_,lower,upper⟩ := L.split_and inequalities
  have twice : Denotes D (glob 56 ⋆ c) (k+k) := (one (L .twice) c).conv.trans (L.add z z)
  exact ⟨L.le_elim lo x z,L.lt_elim hi z y,path_number equal z (L.half (L.add x y)),
    L.le_elim lower twice (L.add x y),L.lt_elim upper (L.add x y) (.arg S (.arg S twice))⟩

end Library
end Oath.BIR
