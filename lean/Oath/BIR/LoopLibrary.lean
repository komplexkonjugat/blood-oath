import Oath.BIR.Adequacy

/- The contract library starts at 202. In frozen graphs the two
   specification definitions come first, so the same bodies start at
   204. Pin the relocated definitions used here, including EqualRuns;
   no invariant, variant or producer proof term is inspected. -/
namespace Oath.BIR.Loop
open Term Model

abbrev familyTy := N ⇒' glob 91
abbrev postTy := N ⇒' univ 0
abbrev existsNat (body : Term) := con .sigma ⋆ N ⋆ lam N body
abbrev normal (r : Term) := holdsT (glob 92 ⋆ r)
abbrev equal (a b : Term) :=
  andT (normal a) (andT (normal b) (ident N (glob 94 ⋆ a) (glob 94 ⋆ b)))

def visitsBody (base : Nat) :=
  lam (univ 0) (lam (glob base ⋆ ♯0) (lam N
    (inductionN (♯3 ⇒' glob 91) (lam ♯2 (glob 97))
      (lam N (lam (♯3 ⇒' glob 91) (lam ♯4 (♯4 ⋆ ♯0 ⋆ ♯1)))) ♯0)))

inductive Pin where
  | step | visits | returns | finite | terminates | exactRun | live | equalRuns
  deriving DecidableEq

def Pin.all : List Pin := [.step,.visits,.returns,.finite,.terminates,.exactRun,.live,.equalRuns]

def Pin.entry (b : Nat) : Pin → Nat × Term
  | .step => (b,lam (univ 0) (♯0 ⇒' (♯1 ⇒' glob 91) ⇒' glob 91))
  | .visits => (b+1,visitsBody b)
  | .returns => (b+2,lam postTy (lam (glob 91) (andT (normal ♯0) (♯1 ⋆ (glob 94 ⋆ ♯0)))))
  | .finite => (b+3,lam postTy (lam familyTy (existsNat (glob (b+2) ⋆ ♯2 ⋆ (♯1 ⋆ ♯0)))))
  | .terminates => (b+4,lam B (lam postTy (lam familyTy
      (holdsT ♯2 ⇒' glob (b+3) ⋆ ♯2 ⋆ ♯1))))
  | .exactRun => (b+5,lam B (lam postTy (lam familyTy
      (andT (glob (b+4) ⋆ ♯2 ⋆ ♯1 ⋆ ♯0)
        (holdsT (glob 82 ⋆ ♯2) ⇒' holdsT (glob 93 ⋆ (♯1 ⋆ Z)))))))
  | .live => (b+6,lam B (lam familyTy (existsNat (glob 101 ⋆ ♯2 ⋆ (♯1 ⋆ ♯0)))))
  | .equalRuns => (b+14,lam familyTy (lam familyTy
      (existsNat (existsNat (equal (♯3 ⋆ ♯1) (♯2 ⋆ ♯0))))))

def pinned (m : Module) (base : Nat) :=
  Pin.all.all fun s => decide (definitionAt m (s.entry base).1 = some (s.entry base).2)

def Pins (D : Defs) (base : Nat) :=
  ∀ s : Pin, Red D (glob (s.entry base).1) (s.entry base).2

theorem pins_of_checked (h : Derives [] m ps E) (p : pinned m base = true) :
    Pins (interpretation E) base := by
  intro s
  have all : ∀ k : Pin, k ∈ Pin.all := by intro k; cases k <;> decide
  exact checked_def h (of_decide_eq_true (List.all_eq_true.mp p s (all s)))

-- A dependent pair may contain an opaque witness. First extract a
-- mathematical Nat, then transport the second component by conversion.
theorem witness (h : Has D t (existsNat P)) :
    ∃ n y, Has D y (inst P (numeral n)) := by
  obtain ⟨x,y,hx,hy,_⟩ := canonical_pair h
  obtain ⟨n,eq⟩ := canonical_number hx.number
  exact ⟨n,y,hy.cast ((Conv.arg _ eq).trans (.root .beta))⟩

def Denotation (D : Defs) (run : Term) (r : Nat → Result) :=
  ∀ k, Conv D (run ⋆ numeral k) (r k).pack

private theorem imply (h : Has D f (A ⇒' shift 1 P)) (a : Has D x A) :
    Has D (f ⋆ x) P := by simpa only [inst_shift] using h.applyPi a

namespace Pins
variable {D : Defs} {base : Nat} (pins : Pins D base) (L : Library D)
include pins L

theorem finite (h : Has D t (glob (base+3) ⋆ P ⋆ run)) (eq : Denotation D run r) :
    ∃ k, (r k).normal = true ∧ ∃ y, Has D y (P ⋆ numeral (r k).value) := by
  let body := glob (base+2) ⋆ shift 1 P ⋆ (shift 1 run ⋆ ♯0)
  have pack : Has D t (existsNat body) := h.cast (two (pins .finite) P run).conv
  obtain ⟨k,y,hy⟩ := witness pack
  change Has D y (glob (base+2) ⋆ inst (shift 1 P) (numeral k) ⋆
    (inst (shift 1 run) (numeral k) ⋆ numeral k)) at hy
  rw [inst_shift,inst_shift] at hy
  have pair : Has D y (andT (normal (run ⋆ numeral k)) (P ⋆ (glob 94 ⋆ (run ⋆ numeral k)))) :=
    hy.cast (two (pins .returns) _ _).conv
  obtain ⟨_,_,a,b⟩ := L.split_and pair
  exact ⟨k,L.holds_elim a (L.normal (eq k)),_,b.cast (.arg P (L.value (eq k)))⟩

theorem terminates (h : Has D t (glob (base+4) ⋆ d ⋆ P ⋆ run))
    (dom : Truth D d true) (eq : Denotation D run r) :
    ∃ k, (r k).normal = true ∧ ∃ y, Has D y (P ⋆ numeral (r k).value) := by
  have f : Has D t (holdsT d ⇒' shift 1 (glob (base+3) ⋆ P ⋆ run)) :=
    h.cast (three (pins .terminates) d P run).conv
  exact pins.finite L (imply f (L.holds_intro dom)) eq

theorem exactRun (h : Has D t (glob (base+5) ⋆ d ⋆ P ⋆ run))
    (dom : Truth D d b) (eq : Denotation D run r) :
    (b = true → ∃ k, (r k).normal = true ∧ ∃ y, Has D y (P ⋆ numeral (r k).value)) ∧
    (b = false → (r 0).excluded = true) := by
  have pair : Has D t (andT (glob (base+4) ⋆ d ⋆ P ⋆ run)
      (holdsT (glob 82 ⋆ d) ⇒' shift 1 (holdsT (glob 93 ⋆ (run ⋆ Z))))) :=
    h.cast (three (pins .exactRun) d P run).conv
  obtain ⟨_,_,yes,no⟩ := L.split_and pair
  constructor
  · rintro rfl; exact pins.terminates L yes dom eq
  · rintro rfl
    exact L.holds_elim (imply no (L.holds_intro (L.neg dom))) (L.excluded (eq 0))

theorem live (h : Has D t (glob (base+6) ⋆ d ⋆ run))
    (dom : Truth D d b) (eq : Denotation D run r) :
    b = true ∧ ∃ k, (r k).normal = true := by
  let body := glob 101 ⋆ shift 1 d ⋆ (shift 1 run ⋆ ♯0)
  have pack : Has D t (existsNat body) := h.cast (two (pins .live) d run).conv
  obtain ⟨k,y,hy⟩ := witness pack
  change Has D y (glob 101 ⋆ inst (shift 1 d) (numeral k) ⋆
    (inst (shift 1 run) (numeral k) ⋆ numeral k)) at hy
  rw [inst_shift,inst_shift] at hy
  obtain ⟨a,n⟩ := L.admitted hy dom (eq k)
  exact ⟨a,k,n⟩

theorem equalRuns (h : Has D t (glob (base+14) ⋆ left ⋆ right))
    (a : Denotation D left u) (b : Denotation D right v) :
    ∃ i j, (u i).normal = true ∧ (v j).normal = true ∧ (u i).value = (v j).value := by
  let body := existsNat (equal (shift 1 (shift 1 left) ⋆ ♯1) (shift 1 (shift 1 right) ⋆ ♯0))
  have pack : Has D t (existsNat body) := h.cast (two (pins .equalRuns) left right).conv
  obtain ⟨i,y,hy⟩ := witness pack
  have undo (s : Term) : sub (up (push (numeral i) var)) (shift 1 (shift 1 s)) =
      shift 1 s := by
    unfold shift
    rw [sub_rename,sub_rename,rename_as_sub]
    rfl
  change Has D y (existsNat (equal
    (sub (up (push (numeral i) var)) (shift 1 (shift 1 left)) ⋆ shift 1 (numeral i))
    (sub (up (push (numeral i) var)) (shift 1 (shift 1 right)) ⋆ ♯0))) at hy
  rw [undo,undo] at hy
  obtain ⟨j,z,hz⟩ := witness hy
  change Has D z (equal (inst (shift 1 left) (numeral j) ⋆ inst (shift 1 (numeral i)) (numeral j))
    (inst (shift 1 right) (numeral j) ⋆ numeral j)) at hz
  rw [inst_shift,inst_shift,inst_shift] at hz
  obtain ⟨_,_,l,rest⟩ := L.split_and hz
  obtain ⟨_,_,r,val⟩ := L.split_and rest
  exact ⟨i,j,L.holds_elim l (L.normal (a i)),L.holds_elim r (L.normal (b j)),
    path_number val (L.value (a i)) (L.value (b j))⟩

end Pins
end Oath.BIR.Loop
