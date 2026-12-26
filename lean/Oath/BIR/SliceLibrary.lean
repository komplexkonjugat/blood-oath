import Oath.BIR.Loop
import Oath.BIR.Signed
import Oath.BIR.Slice

/- Pin the small set of definitions used by the Library translation at
   their *relocated* addresses. The sequence/search lemmas between them
   are ordinary checked declarations; the interpretation never uses their
   names, the producer's dependency graph or a bounded evaluator. -/
namespace Oath.BIR.Slice
open Term Model

abbrev listT (A : Term) := con .list ⋆ A
abbrev lists := listT N
abbrev nil := con .empty ⋆ N
abbrev link (x xs : Term) := con .link ⋆ N ⋆ x ⋆ xs
abbrev fold (A P z f xs : Term) := con .listElim ⋆ A ⋆ lam (listT A) P ⋆ z ⋆ f ⋆ xs
abbrev size (xs : Term) := glob 238 ⋆ N ⋆ xs
abbrev cap (w : Nat) := glob 45 ⋆ numeral w
abbrev within (w : Nat) (x : Term) := lessEq x (cap w)
abbrev conjunction (a b : Term) := glob 16 ⋆ a ⋆ b
abbrev lengthStep (A A' : Term) := lam A (lam (listT A') (lam N (S ⋆ ♯0)))
abbrev wordsStep := lam N (lam lists (lam B (conjunction (within 32 ♯2) ♯0)))
abbrev narrowBody (w : Nat) := lam N (glob 11 ⋆ N ⋆ within w ♯0 ⋆ ♯0 ⋆
  (glob 79 ⋆ ♯0 ⋆ (S ⋆ cap w)))
abbrev dropStep := lam N (lam (lists ⇒' lists) (lam lists (♯1 ⋆ (glob 242 ⋆ N ⋆ ♯0))))

inductive Pin where
  | length | head | tail | drop | words | read | narrow
  deriving DecidableEq

def Pin.all : List Pin := [.length,.head,.tail,.drop,.words,.read,.narrow]

def Pin.entry : Pin → Nat × Term
  | .length => (238,lam (univ 0) (lam (listT ♯0) (fold ♯1 N Z (lengthStep ♯1 ♯2) ♯0)))
  | .head => (241,lam (univ 0) (lam ♯0 (lam (listT ♯1)
      (fold ♯2 ♯3 ♯1 (lam ♯2 (lam (listT ♯3) (lam ♯4 ♯2))) ♯0))))
  | .tail => (242,lam (univ 0) (lam (listT ♯0)
      (fold ♯1 (listT ♯2) (con .empty ⋆ ♯1)
        (lam ♯1 (lam (listT ♯2) (lam (listT ♯3) ♯1))) ♯0)))
  | .drop => (323,lam (univ 0) (lam N (inductionN (listT ♯2 ⇒' listT ♯3) (lam (listT ♯1) ♯0)
      (lam N (lam (listT ♯2 ⇒' listT ♯3) (lam (listT ♯3) (♯1 ⋆ (glob 242 ⋆ ♯4 ⋆ ♯0))))) ♯0)))
  | .words => (385,lam lists (fold N B Y wordsStep ♯0))
  | .read => (386,lam lists (lam N (glob 241 ⋆ N ⋆ Z ⋆ (glob 323 ⋆ N ⋆ ♯0 ⋆ ♯1))))
  | .narrow => (387,narrowBody 32)

def pinned (m : Module) := BIR.pinned m && signedPins m && Loop.pinned m 202 &&
  Pin.all.all fun s => decide (definitionAt m s.entry.1 = some s.entry.2)

structure Pins (D : Defs) : Prop where
  words : Signed D
  loop : Loop.Pins D 202
  atSlot : ∀ s : Pin, Red D (glob s.entry.1) s.entry.2

theorem pins_of_checked (h : Derives [] m ps E) (p : pinned m = true) :
    Pins (interpretation E) := by
  simp only [pinned,Bool.and_eq_true] at p
  obtain ⟨⟨⟨lib,a⟩,b⟩,c⟩ := p
  refine ⟨signed_of_checked h (library_of_checked h lib) a,Loop.pins_of_checked h b,?_⟩
  intro s
  have all : ∀ k : Pin, k ∈ Pin.all := by intro k; cases k <;> decide
  exact checked_def h (of_decide_eq_true (List.all_eq_true.mp c s (all s)))

def quoteList : List Nat → Term
  | [] => nil
  | n::xs => link (numeral n) (quoteList xs)

theorem quote_has (D : Defs) (xs : List Nat) : Has D (quoteList xs) lists := by
  apply Has.ofCode (seqCode .natural)
  induction xs with
  | nil => exact .empty (.refl _)
  | cons n xs ih => exact .link (numeral_has D n) ih (.refl _)

theorem quote_closed (xs : List Nat) : Closed (quoteList xs) := by
  intro σ
  induction xs <;> simp only [quoteList,link,nil,N,sub,sub_numeral, *]

-- This follows the Blood encoder's cutoff and bit order exactly. Stop
-- once the quotient is zero, even when the initial fuel is a large Nat.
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

def compactList : List Nat → Term
  | [] => nil
  | n::xs => link (compact n) (compactList xs)

def represented (xs : List Nat) := xs.all fun n => decide (n < 2^32)

namespace Pins
variable {D : Defs} (l : Pins D)
include l

theorem supported : (Encoding.compact 0).supported D := ⟨by nofun,l.words.mul⟩

theorem number (n : Nat) : Denotes D (compact n) n := by
  unfold compact
  split
  · exact .refl _
  · simpa only [bits_value (Nat.le_refl n)] using l.words.digit_denotes (bits n n)

theorem sequence (xs : List Nat) : Conv D (compactList xs) (quoteList xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x _ ih => exact (Conv.arg _ (l.number x)).app ih

theorem length (a : Conv D t (quoteList xs)) : Denotes D (size t) xs.length := by
  refine (Conv.arg _ a).trans ((two (l.atSlot .length) _ _).conv.trans ?_)
  change Denotes D (fold N N Z (lengthStep N N) (quoteList xs)) xs.length
  clear a
  induction xs with
  | nil => exact .root .lz
  | cons x xs ih =>
    exact (Conv.root .ls).trans ((three (Red.refl (a := lengthStep N N)) _ _ _).conv.trans (.arg S ih))

theorem elements (a : Conv D t (quoteList xs)) :
    Truth D (glob 385 ⋆ t) (represented xs) := by
  refine (Conv.arg _ a).trans ((one (l.atSlot .words) _).conv.trans ?_)
  change Truth D (fold N B Y wordsStep (quoteList xs)) (represented xs)
  clear a
  induction xs with
  | nil => exact .root .lz
  | cons x xs ih =>
    refine (Conv.root .ls).trans ((three (Red.refl (a := wordsStep)) _ _ _).conv.trans ?_)
    exact l.words.base.both (l.words.base.fits (bits := 32) (n := x) (.refl _) (.refl _)) ih

theorem tail (x xs) :
    Conv D (glob 242 ⋆ N ⋆ quoteList (x::xs)) (quoteList xs) := by
  refine (two (l.atSlot .tail) _ _).conv.trans ((Conv.root .ls).trans ?_)
  exact (three (Red.refl (a := lam N (lam lists (lam lists ♯1)))) _ _ _).conv

theorem head (x xs) :
    Denotes D (glob 241 ⋆ N ⋆ Z ⋆ quoteList (x::xs)) x := by
  refine (three (l.atSlot .head) _ _ _).conv.trans ((Conv.root .ls).trans ?_)
  exact (three (Red.refl (a := lam N (lam lists (lam N ♯2)))) _ _ _).conv

-- No property of head_or on [] is used. A successful lookup supplies
-- the Link constructor on which both projections have a meaning.
theorem read (a : Conv D t (quoteList xs)) (b : Denotes D i j) (ok : xs[j]? = some n) :
    Denotes D (glob 386 ⋆ t ⋆ i) n := by
  have unfoldDrop := (two (l.atSlot .drop) N (numeral j)).conv
  refine ((Conv.arg _ a).app b).trans ((two (l.atSlot .read) _ _).conv.trans
    ((Conv.arg (glob 241 ⋆ N ⋆ Z) (unfoldDrop.fn _)).trans ?_))
  let rest := fun k => inductionN (lists ⇒' lists) (lam lists ♯0) dropStep (numeral k)
  change Denotes D (glob 241 ⋆ N ⋆ Z ⋆ (rest j ⋆ quoteList xs)) n
  clear a b unfoldDrop
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ok
      have z : Conv D (rest 0) (lam lists ♯0) := .root .nz
      exact (Conv.arg _ ((z.fn _).trans (.root .beta))).trans (l.head n xs)
  | succ j ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have step : Conv D (rest (j+1)) (dropStep ⋆ numeral j ⋆ rest j) := .root .ns
      have next : Conv D (rest (j+1) ⋆ quoteList (x::xs)) (rest j ⋆ quoteList xs) := by
        refine (step.fn _).trans ((three (Red.refl (a := dropStep)) _ _ _).conv.trans ?_)
        exact .arg (rest j) (l.tail x xs)
      exact (Conv.arg _ next).trans (ih ok)

private theorem mask (w n : Nat) (h : Red D op (narrowBody w)) :
    Denotes D (op ⋆ numeral n) (n % 2^w) := by
  have pos := Nat.two_pow_pos w
  have den : Denotes D (S ⋆ cap w) (2^w) := by
    have c := l.words.base.capacity (n := w) (.refl _)
    rw [← Nat.sub_add_cancel pos]
    exact .arg S c
  have test := l.words.base.fits (n := n) (bits := w) (.refl _) (.refl _)
  refine (one h _).conv.trans ?_
  simp only [sub,sub_numeral,pushMany,push]
  refine (l.words.base.choose N test _ _).trans ?_
  split
  · rw [Nat.mod_eq_of_lt (of_decide_eq_true ‹_›)]
  · exact l.words.base.remainder (.refl _) den pos

theorem trunc (a : Denotes D x n) : Denotes D (glob 387 ⋆ x) (narrow n) :=
  (Conv.arg _ a).trans (l.mask 32 n (l.atSlot .narrow))

end Pins
end Oath.BIR.Slice
