import Oath.Consistency
import Oath.Graph

/- The semantic interface to checked object code. Compare the expanded
   bodies of the definitions we actually use, at their relocated slots.
   The names of declarations, the proof producer, and all private helper
   theorems are irrelevant to these equations. -/
namespace Oath.BIR
open Term Model

def definitionAt (m : Module) (i : Nat) : Option Term := do
  let d ← m[i]?
  table i (← d.definition)

def theoremAt (m : Module) (i : Nat) : Option Term := do
  let d ← m[i]?
  guard d.definition.isNone
  table i d.statement

theorem checked_def (h : Derives [] m ps E) (get : definitionAt m i = some body) :
    Red (interpretation E) (glob i) body := by
  simp only [definitionAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at get
  obtain ⟨d,a,t,b,c⟩ := get
  obtain ⟨v,e,_,_,f⟩ := h.binding a
  have val := f t b
  simp only [List.length_nil,Nat.zero_add] at e val
  rw [val] at c
  cases c
  exact .step .refl (.delta (by simp [interpretation,e]) ((h.valid .start).closed e).2)

theorem checked_root (h : Derives [] m ps E) (get : theoremAt m i = some A) :
    Has (interpretation E) (glob i) A := by
  simp only [theoremAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at get
  obtain ⟨d,a,_,_,t⟩ := get
  obtain ⟨b,e,_,val,_⟩ := h.binding a
  simp only [List.length_nil,Nat.zero_add] at e val
  rw [val] at t
  cases t
  have v := h.valid .start
  exact sound v (.glob e (v.closed e).1)

def numeral : Nat → Term
  | 0 => con .zero
  | n+1 => con .succ ⋆ numeral n

def boolean (b : Bool) : Term := if b then con .yes else con .no

abbrev N := con .nat
abbrev B := con .bool
abbrev Z := con .zero
abbrev Y := con .yes
abbrev F := con .no
abbrev S := con .succ
abbrev ident (A a b : Term) := con .id ⋆ A ⋆ a ⋆ b
abbrev andT (a b : Term) := glob 8 ⋆ a ⋆ b
abbrev holdsT (b : Term) := glob 9 ⋆ b
abbrev plus (x y : Term) := glob 0 ⋆ x ⋆ y
abbrev lessEq (x y : Term) := glob 21 ⋆ x ⋆ y
abbrev below (x y : Term) := glob 22 ⋆ x ⋆ y
abbrev proj (op : Prim) (a b v : Term) := con op ⋆ a ⋆ lam a b ⋆ v
abbrev mkPair (a b x y : Term) := con .pair ⋆ a ⋆ lam a b ⋆ x ⋆ y
abbrev flags (a b n : Term) := mkPair B (andT B N) a (mkPair B N b n)
abbrev inductionN (P z s n : Term) := con .natElim ⋆ lam N P ⋆ z ⋆ s ⋆ n

def addStep := lam N (lam N (S ⋆ ♯0))
def capStep := lam N (lam N (S ⋆ plus ♯0 ♯0))
def cmpStep := lam N (lam (N ⇒' B) (lam N
  (inductionN B F (lam N (lam B (♯3 ⋆ ♯1))) ♯0)))
def remStep := lam N (lam (N ⇒' N) (lam N
  (inductionN N Z (lam N (lam N (♯3 ⋆ ♯1))) ♯0)))
def halfStep := lam N (lam (andT N N)
  (mkPair N N (S ⋆ proj .second N N ♯0) (proj .first N N ♯0)))
def advanceBody :=
  let q := proj .first N N ♯0
  let r := S ⋆ proj .second N N ♯0
  lam N (lam (andT N N) (glob 11 ⋆ andT N N ⋆ below r ♯1 ⋆
    mkPair N N q r ⋆ mkPair N N (S ⋆ q) Z))
def divideStep (d : Term) := lam N (lam (andT N N) (glob 76 ⋆ shift 1 (shift 1 d) ⋆ ♯0))
def divideBody := lam N (lam N (inductionN (andT N N) (mkPair N N Z Z) (divideStep ♯0) ♯1))
def productBody := lam N (lam N (inductionN N Z (lam N (lam N (plus ♯2 ♯0))) ♯1))

inductive Symbol where
  | add | and | holds | choose | both | le | lt | leType | ltType | same
  | capacity | halves | half | fits | twice | remove | sub | advance | divmod | quotient | remainder | neg
  | run | normal | excluded | value | returned | denied | fault | branch
  | guard | total | admitted | correct | mean
  deriving DecidableEq

def Symbol.all : List Symbol :=
  [.add,.and,.holds,.choose,.both,.le,.lt,.leType,.ltType,.same,
   .capacity,.halves,.half,.fits,.twice,.remove,.sub,.advance,.divmod,.quotient,.remainder,.neg,
   .run,.normal,.excluded,.value,.returned,.denied,.fault,.branch,
   .guard,.total,.admitted,.correct,.mean]

def Symbol.entry : Symbol → Nat × Term
  | .add => (0,lam N (lam N (inductionN N ♯0 addStep ♯1)))
  | .and => (8,lam (univ 0) (lam (univ 0) (con .sigma ⋆ ♯1 ⋆ lam ♯1 ♯1)))
  | .holds => (9,lam B (ident B ♯0 Y))
  | .choose => (11,lam (univ 0) (lam B (lam ♯1 (lam ♯2
      (con .boolElim ⋆ lam B ♯4 ⋆ ♯1 ⋆ ♯0 ⋆ ♯2)))))
  | .both => (16,lam B (lam B (glob 11 ⋆ B ⋆ ♯1 ⋆ ♯0 ⋆ F)))
  | .le => (21,lam N (inductionN (N ⇒' B) (lam N Y) cmpStep ♯0))
  | .lt => (22,lam N (lam N (lessEq (S ⋆ ♯1) ♯0)))
  | .leType => (23,lam N (lam N (holdsT (lessEq ♯1 ♯0))))
  | .ltType => (24,lam N (lam N (holdsT (below ♯1 ♯0))))
  | .same => (37,lam N (lam N (glob 16 ⋆ lessEq ♯1 ♯0 ⋆ lessEq ♯0 ♯1)))
  | .capacity => (45,lam N (inductionN N Z capStep ♯0))
  | .halves => (50,lam N (inductionN (andT N N) (mkPair N N Z Z) halfStep ♯0))
  | .half => (52,lam N (proj .second N N (glob 50 ⋆ ♯0)))
  | .fits => (55,lam N (lam N (glob 23 ⋆ ♯0 ⋆ (glob 45 ⋆ ♯1))))
  | .twice => (56,lam N (plus ♯0 ♯0))
  | .remove => (61,lam N (inductionN (N ⇒' N) (lam N ♯0) remStep ♯0))
  | .sub => (62,lam N (lam N (glob 61 ⋆ ♯0 ⋆ ♯1)))
  | .advance => (76,advanceBody)
  | .divmod => (77,divideBody)
  | .quotient => (78,lam N (lam N (proj .first N N (glob 77 ⋆ ♯1 ⋆ ♯0))))
  | .remainder => (79,lam N (lam N (proj .second N N (glob 77 ⋆ ♯1 ⋆ ♯0))))
  | .neg => (82,lam B (glob 11 ⋆ B ⋆ ♯0 ⋆ F ⋆ Y))
  | .run => (91,andT B (andT B N))
  | .normal => (92,lam (glob 91) (proj .first B (andT B N) ♯0))
  | .excluded => (93,lam (glob 91) (proj .first B N (proj .second B (andT B N) ♯0)))
  | .value => (94,lam (glob 91) (proj .second B N (proj .second B (andT B N) ♯0)))
  | .returned => (95,lam N (flags Y F ♯0))
  | .denied => (96,flags F Y Z)
  | .fault => (97,flags F F Z)
  | .branch => (98,lam B (lam (glob 91) (lam (glob 91) (glob 11 ⋆ glob 91 ⋆ ♯2 ⋆ ♯1 ⋆ ♯0))))
  | .guard => (99,lam B (lam (glob 91) (glob 98 ⋆ ♯1 ⋆ ♯0 ⋆ glob 97)))
  | .total => (100,lam B (lam (glob 91) (andT (ident B (glob 92 ⋆ ♯0) ♯1)
      (ident B (glob 93 ⋆ ♯0) (glob 82 ⋆ ♯1)))))
  | .admitted => (101,lam B (lam (glob 91) (andT (holdsT ♯1) (holdsT (glob 92 ⋆ ♯0)))))
  | .correct => (105,lam B (lam (N ⇒' univ 0) (lam (glob 91)
      (andT (glob 100 ⋆ ♯2 ⋆ ♯0) (holdsT ♯2 ⇒' ♯2 ⋆ (glob 94 ⋆ ♯1))))))
  | .mean => (108,lam N (lam N (lam N
      (andT (andT (glob 23 ⋆ ♯2 ⋆ ♯0) (glob 24 ⋆ ♯0 ⋆ ♯1))
        (andT (ident N ♯0 (glob 52 ⋆ plus ♯2 ♯1))
          (andT (glob 23 ⋆ (glob 56 ⋆ ♯0) ⋆ plus ♯2 ♯1)
            (glob 24 ⋆ plus ♯2 ♯1 ⋆ (S ⋆ (S ⋆ (glob 56 ⋆ ♯0))))))))))

def pinned (m : Module) := Symbol.all.all fun s =>
  decide (definitionAt m s.entry.1 = some s.entry.2)

def Library (D : Defs) := ∀ s : Symbol, Red D (glob s.entry.1) s.entry.2

theorem library_of_checked (h : Derives [] m ps E) (p : pinned m = true) :
    Library (interpretation E) := by
  intro s
  have all : ∀ k : Symbol, k ∈ Symbol.all := by intro k; cases k <;> decide
  exact checked_def h (of_decide_eq_true (List.all_eq_true.mp p s (all s)))

-- Simultaneous substitution through a telescope. The first beta step
-- establishes the shape expected by the existing betaMany lemma.
theorem one (h : Red D f (lam a t)) (x : Term) :
    Red D (f ⋆ x) (sub (pushMany [x]) t) :=
  (h.app .refl).step (.root .beta)

theorem two (h : Red D f (lam a (lam b t))) (x y : Term) :
    Red D (f ⋆ x ⋆ y) (sub (pushMany [y,x]) t) :=
  (one h x).betaMany y

theorem three (h : Red D f (lam a (lam b (lam c t)))) (x y z : Term) :
    Red D (f ⋆ x ⋆ y ⋆ z) (sub (pushMany [z,y,x]) t) :=
  (two h x y).betaMany z

theorem four (h : Red D f (lam a (lam b (lam c (lam d t))))) (x y z w : Term) :
    Red D (f ⋆ x ⋆ y ⋆ z ⋆ w) (sub (pushMany [w,z,y,x]) t) :=
  (three h x y z).betaMany w

end Oath.BIR
