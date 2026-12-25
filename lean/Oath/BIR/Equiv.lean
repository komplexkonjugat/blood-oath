import Oath.BIR.Frozen

/- A consumer selects two ordered implementations and one mathematical
   specification. The only proof input is the combined checked graph:
   recover both local entry/live pairs and the final equality after
   relocation. Duplicated implementations may share a single pair. -/
namespace Oath.BIR
open Term Model

structure Equiv where
  domain : Term
  function : Term
  leftName : List Nat
  rightName : List Nat
  leftWitness : Nat
  rightWitness : Nat

namespace Equiv
variable (c : Equiv)

def left : Frozen := ⟨c.leftName,c.domain,c.function,c.leftWitness⟩
def right : Frozen := ⟨c.rightName,c.domain,c.function,c.rightWitness⟩

def pair (g : Graph) (recursive : Bool) : Option (Nat × Nat) := do
  let root ← g.getLast?
  guard (root.spec.length = 1)
  let libs := if recursive then [1,2,3] else [1,2]
  guard (root.deps.take libs.length = libs)
  match root.deps.drop libs.length with
  | [i] => return (i,i)
  | [i,j] => guard (i ≠ j); return (i,j)
  | _ => none

def family (t : Computation) (a : Term) :=
  (t.check Frozen.representation).family 204 .signed (arguments a Z)

def equality (u v : Computation) :=
  N ⇒' holdsT (glob 202 ⋆ ♯0) ⇒' (glob 218 ⋆ family u ♯1 ⋆ family v ♯1)

def validate (a b : List Nat) (g : Graph) :=
  let m := Graph.statements g
  (linkRun .frozen a).any fun (p,u) =>
    (linkRun .frozen b).any fun (q,v) =>
      let recurs := u.recursive || v.recursive
      (pair g recurs).any fun (i,j) =>
        Frozen.libraries g true recurs && pinned m && signedPins m && Loop.pinned m 204 &&
        decide (recurs = true → Calls.pinned m 221 = true) &&
        c.left.rootsAt g m i p u && c.right.rootsAt g m j q v &&
        decide (theoremAt m (m.length-1) = some (equality u v))

def Substitutes (p q : Program) (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ x, dom x = true → x < 2^63 ∧ ∃ r,
    Completes p .frozen (inputs x 0) (.normal r) ∧
    Completes q .frozen (inputs x 0) (.normal r) ∧ r = value x

structure Adequate (c : Equiv) (p q : Program) (dom : Nat → Bool) (value : Nat → Nat) : Prop where
  first : c.left.Adequate dom value p
  second : c.right.Adequate dom value q
  substitute : Substitutes p q dom value

private theorem instance_goal (L : Library D) (h : Has D f (equality u v))
    (dom : Truth D (glob 202 ⋆ numeral x) true) :
    ∃ t, Has D t (glob 218 ⋆ family u (numeral x) ⋆ family v (numeral x)) := by
  rw [← sub_var (equality u v)] at h
  have root := (h.ap (numeral_has D x)).ap (L.holds_intro dom)
  simp only [family,sub,Computation.sub_family,arguments_sub,push,Z] at root
  exact ⟨_,root⟩

-- Use both witnesses of EqualRuns. Determinism identifies the common
-- machine result with the result proved by the consumer's first entry.
theorem sound (spec : c.left.Interprets dom value)
    (h : Derives [] m ps E) (l : Signed (interpretation E))
    (pins : Loop.Pins (interpretation E) 204)
    (calls : (u.recursive || v.recursive) = true → Calls.Pins (interpretation E) 221)
    (ra : Computation.Matches p .frozen u) (rb : Computation.Matches q .frozen v)
    (a : c.left.rootsAt g m i p u = true) (b : c.right.rootsAt g m j q v = true)
    (root : theoremAt m (m.length-1) = some (equality u v)) :
    c.Adequate p q dom value := by
  have leftPins : Computation.Pins (interpretation E) 204 u :=
    ⟨fun _ => pins,fun e => calls (Bool.or_eq_true_iff.mpr (.inl e))⟩
  have rightPins : Computation.Pins (interpretation E) 204 v :=
    ⟨fun _ => pins,fun e => calls (Bool.or_eq_true_iff.mpr (.inr e))⟩
  obtain ⟨d,first⟩ := c.left.rootsAt_sound spec h l leftPins ra a
  obtain ⟨_,second⟩ := c.right.rootsAt_sound spec h l rightPins rb b
  refine ⟨first,second,?_⟩
  intro x hx
  have domain : Truth (interpretation E) (glob 202 ⋆ numeral x) (dom x) :=
    (d.conv.fn _).trans (spec l x).1
  rw [hx] at domain
  obtain ⟨_,goal⟩ := instance_goal l.base (checked_root h root) domain
  have args := arguments_denote (interpretation E) x 0
  have leftRun := Computation.family_denotes l.base (leftPins.check _) l.supported args
    (Computation.well_formed ra Frozen.representation)
  have rightRun := Computation.family_denotes l.base (rightPins.check _) l.supported args
    (Computation.well_formed rb Frozen.representation)
  obtain ⟨_,_,a,b,eq⟩ := pins.equalRuns l.base goal leftRun rightRun
  obtain ⟨bound,fin⟩ := Frozen.normal ra a
  obtain ⟨_,other⟩ := Frozen.normal rb b
  have agree := (first.point x hx).2.2.2 _ fin.1
  rw [← eq] at other
  exact ⟨bound,_,fin,other,Outcome.normal.inj agree⟩

/-- Two literal linked envelopes, a consumer interpretation, and one
    OGS1/OGP1 check entail total semantic substitution and both admissions. -/
theorem checkGraph_adequate (spec : c.left.Interprets dom value) (ok : checkGraph fuel g = true)
    (accept : c.validate a b g = true) :
    ∃ p q, decode a = some p ∧ decode b = some q ∧ c.Adequate p q dom value := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,u,da,ra,more⟩ := linked_run accept
  obtain ⟨q,v,db,rb,good⟩ := linked_run more
  cases e : pair g (u.recursive || v.recursive) with
  | none => simp [e] at good
  | some ij =>
    obtain ⟨i,j⟩ := ij
    simp only [e,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨⟨⟨⟨_,lib⟩,s⟩,loops⟩,calls⟩,first⟩,second⟩,root⟩ := good
    have l := signed_of_checked h (library_of_checked h lib) s
    exact ⟨p,q,da,db,c.sound spec h l (Loop.pins_of_checked h loops)
      (fun r => Calls.pins_of_checked h (calls r)) ra rb first second root⟩

end Equiv
end Oath.BIR
