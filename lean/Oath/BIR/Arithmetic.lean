import Oath.BIR.Canonical

/- Denotation of the transparent scalar library. These inductions are
   over mathematical inputs, not over a bounded evaluator or test set. -/
namespace Oath.BIR
open Term Model
variable {D : Defs}

private abbrev foldN (P z s : Term) (n : Nat) := inductionN P z s (numeral n)

private theorem unfold_succ (P z s : Term) (n : Nat) :
    Red D (foldN P z s (n+1)) (s ⋆ numeral n ⋆ foldN P z s n) :=
  .step .refl (.root .ns)

private theorem sum (a b : Nat) :
    Denotes D (foldN N (numeral b) addStep a) (a+b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact .root .nz
  | succ a ih =>
    rw [Nat.succ_add]
    refine (unfold_succ _ _ addStep a).conv.trans ?_
    exact (two (Red.refl (a := addStep)) _ _).conv.trans (.arg S ih)

-- Both le and remove descend on the left argument, then inspect the
-- right argument and apply the recursive function to its predecessor.
private abbrev inspect (T z f y : Term) :=
  inductionN T z (lam N (lam T (shift 1 (shift 1 f) ⋆ ♯1))) y

private theorem inspect_succ (T z f : Term) (n : Nat) :
    Conv D (inspect T z f (numeral (n+1))) (f ⋆ numeral n) := by
  have undo (a b : Term) : sub (pushMany [a,b]) (shift 1 (shift 1 f)) = f := by
    unfold shift
    rw [sub_rename,sub_rename]
    exact sub_var f
  let step := lam N (lam T (shift 1 (shift 1 f) ⋆ ♯1))
  refine (unfold_succ T z step n).conv.trans ?_
  refine (two (Red.refl (a := step)) (numeral n) (foldN T z step n)).conv.trans ?_
  rw [sub,undo]
  exact .refl _

private theorem cmp (a b : Nat) :
    Truth D (foldN (N ⇒' B) (lam N Y) cmpStep a ⋆ numeral b) (decide (a ≤ b)) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.zero_le,decide_true]
    exact ((Conv.root .nz).fn _).trans (.root .beta)
  | succ a ih =>
    let f := foldN (N ⇒' B) (lam N Y) cmpStep a
    have h : Conv D (cmpStep ⋆ numeral a ⋆ f ⋆ numeral b) (inspect B F f (numeral b)) :=
      (three (Red.refl (a := cmpStep)) _ _ _).conv
    refine ((unfold_succ _ _ _ a).conv.fn _).trans (h.trans ?_)
    cases b with
    | zero => exact .root .nz
    | succ b =>
      simp only [Nat.succ_le_succ_iff]
      exact (inspect_succ B F f b).trans (ih b)

private theorem remove (a b : Nat) :
    Denotes D (foldN (N ⇒' N) (lam N ♯0) remStep a ⋆ numeral b) (b-a) := by
  induction a generalizing b with
  | zero => exact ((Conv.root .nz).fn _).trans (.root .beta)
  | succ a ih =>
    let f := foldN (N ⇒' N) (lam N ♯0) remStep a
    have h : Conv D (remStep ⋆ numeral a ⋆ f ⋆ numeral b) (inspect N Z f (numeral b)) :=
      (three (Red.refl (a := remStep)) _ _ _).conv
    refine ((unfold_succ _ _ _ a).conv.fn _).trans (h.trans ?_)
    cases b with
    | zero => rw [Nat.zero_sub]; exact .root .nz
    | succ b => rw [Nat.succ_sub_succ_eq_sub]; exact (inspect_succ N Z f b).trans (ih b)

private theorem halves (n : Nat) :
    Conv D (foldN (andT N N) (mkPair N N Z Z) halfStep n)
      (mkPair N N (numeral ((n+1)/2)) (numeral (n/2))) := by
  induction n with
  | zero => exact .root .nz
  | succ n ih =>
    let prev := foldN (andT N N) (mkPair N N Z Z) halfStep n
    have a : Conv D (proj .first N N prev) (numeral ((n+1)/2)) :=
      (Conv.arg _ ih).trans (.root .fst)
    have b : Conv D (proj .second N N prev) (numeral (n/2)) :=
      (Conv.arg _ ih).trans (.root .snd)
    refine (unfold_succ _ _ halfStep n).conv.trans ?_
    refine (two (Red.refl (a := halfStep)) (numeral n) prev).conv.trans ?_
    rw [show (n.succ+1)/2 = (n/2).succ by omega,numeral]
    exact (Conv.arg _ (.arg S b)).app a

namespace Library
variable (L : Library D)
include L

theorem add (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (plus x y) (m+n) :=
  ((Conv.arg _ a).app b).trans ((two (L .add) _ _).conv.trans (sum m n))

theorem sub (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (glob 62 ⋆ x ⋆ y) (m-n) := by
  refine (two (L .sub) x y).conv.trans ?_
  exact ((Conv.arg (glob 61) b).app a).trans
    (((one (L .remove) _).conv.fn _).trans (remove n m))

theorem le (a : Denotes D x m) (b : Denotes D y n) :
    Truth D (lessEq x y) (decide (m ≤ n)) :=
  ((Conv.arg _ a).app b).trans (((one (L .le) _).conv.fn _).trans (cmp m n))

theorem lt (a : Denotes D x m) (b : Denotes D y n) :
    Truth D (below x y) (decide (m < n)) :=
  (two (L .lt) x y).conv.trans (L.le (m := m+1) (.arg S a) b)

theorem choose (T : Term) (a : Truth D c b) (yes no : Term) :
    Conv D (glob 11 ⋆ T ⋆ c ⋆ yes ⋆ no) (if b then yes else no) := by
  refine (((Conv.arg _ a).fn yes).fn no).trans ((four (L .choose) T (boolean b) yes no).conv.trans ?_)
  cases b
  · exact .root .bf
  · exact .root .bt

theorem neg (a : Truth D p b) : Truth D (glob 82 ⋆ p) (!b) := by
  refine (one (L .neg) p).conv.trans ((L.choose B a F Y).trans ?_)
  cases b <;> exact .refl _

theorem both (a : Truth D p u) (b : Truth D q v) :
    Truth D (glob 16 ⋆ p ⋆ q) (u && v) := by
  refine (two (L .both) p q).conv.trans ((L.choose B a q F).trans ?_)
  cases u
  · exact .refl _
  · exact b

theorem same (a : Denotes D x m) (b : Denotes D y n) :
    Truth D (glob 37 ⋆ x ⋆ y) (decide (m = n)) := by
  have e : (decide (m ≤ n) && decide (n ≤ m)) = decide (m = n) := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.le_antisymm_iff]
  rw [← e]
  exact (two (L .same) x y).conv.trans (L.both (L.le a b) (L.le b a))

theorem capacity (a : Denotes D x n) : Denotes D (glob 45 ⋆ x) (2^n-1) := by
  refine (Conv.arg _ a).trans ((one (L .capacity) (numeral n)).conv.trans ?_)
  change Denotes D (foldN N Z capStep n) (2^n-1)
  clear a
  induction n with
  | zero => exact .root .nz
  | succ n ih =>
    have bound := Nat.two_pow_pos n
    rw [show 2^n.succ-1 = ((2^n-1)+(2^n-1)).succ by rw [Nat.pow_succ]; omega]
    refine (unfold_succ _ _ capStep n).conv.trans ?_
    exact (two (Red.refl (a := capStep)) _ _).conv.trans (.arg S (L.add ih ih))

theorem half (a : Denotes D x n) : Denotes D (glob 52 ⋆ x) (n/2) := by
  have pair := (Conv.arg (glob 50) a).trans ((one (L .halves) _).conv.trans (halves n))
  exact (one (L .half) x).conv.trans ((Conv.arg _ pair).trans (.root .snd))

theorem product (pin : Red D op productBody) (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (op ⋆ x ⋆ y) (m*n) := by
  refine ((Conv.arg _ a).app b).trans ((two pin (numeral m) (numeral n)).conv.trans ?_)
  let step := lam N (lam N (plus (shift 1 (shift 1 (numeral n))) ♯0))
  change Denotes D (inductionN N Z step (numeral m)) (m*n)
  have cl : shift 1 (shift 1 (numeral n)) = numeral n := by
    unfold shift
    rw [(numeral_closed n).rename,(numeral_closed n).rename]
  clear a
  induction m with
  | zero => rw [Nat.zero_mul]; exact .root .nz
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*n) n]
    let tail := inductionN N Z step (numeral m)
    have e : Conv D (step ⋆ numeral m ⋆ tail) (plus (numeral n) tail) := by
      refine (two (Red.refl (a := step)) _ _).conv.trans ?_
      simp only [plus,cl,Term.sub,sub_numeral]
      exact .refl _
    exact (Conv.root .ns).trans (e.trans (L.add (.refl _) ih))

-- Interpret the transparent pair recursion, including its reset on the
-- last digit. No concrete dividend needs to be expanded by a validator.
private theorem division (d : Nat) (nz : 0 < d) (n : Nat) :
    Conv D (foldN (andT N N) (mkPair N N Z Z) (divideStep (numeral d)) n)
      (mkPair N N (numeral (n/d)) (numeral (n%d))) := by
  induction n with
  | zero => rw [Nat.zero_div,Nat.zero_mod]; exact .root .nz
  | succ n ih =>
    let step := divideStep (numeral d)
    let prev := foldN (andT N N) (mkPair N N Z Z) step n
    have q : Denotes D (proj .first N N prev) (n/d) :=
      (Conv.arg _ ih).trans (.root .fst)
    have r : Denotes D (proj .second N N prev) (n%d) :=
      (Conv.arg _ ih).trans (.root .snd)
    have e : Conv D (step ⋆ numeral n ⋆ prev) (glob 76 ⋆ numeral d ⋆ prev) := by
      refine (two (Red.refl (a := step)) _ _).conv.trans ?_
      simp only [Term.sub,shift,(numeral_closed d).rename,sub_numeral]
      exact .refl _
    refine (unfold_succ _ _ step n).conv.trans (e.trans ((two (L .advance) _ _).conv.trans ?_))
    have c := L.lt (m := n%d+1) (.arg S r) (y := numeral d) (n := d) (.refl _)
    refine (L.choose (andT N N) c _ _).trans ?_
    have dec := Nat.mod_add_div n d
    by_cases small : n%d+1 < d
    · have h : (n+1)/d = n/d ∧ (n+1)%d = n%d+1 :=
        (Nat.div_mod_unique nz).mpr ⟨by omega,small⟩
      rw [ite_eq_left (decide_eq_true small),h.1,h.2]
      exact (Conv.arg _ q).app (.arg S r)
    · have bound := Nat.mod_lt n nz
      have h : (n+1)/d = n/d+1 ∧ (n+1)%d = 0 :=
        (Nat.div_mod_unique nz).mpr ⟨by rw [Nat.mul_succ]; omega,nz⟩
      rw [ite_eq_right (mt of_decide_eq_true small),h.1,h.2]
      exact (Conv.arg _ (.arg S q)).fn _

theorem quotient (a : Denotes D x n) (b : Denotes D y d) (nz : 0 < d) :
    Denotes D (glob 78 ⋆ x ⋆ y) (n/d) := by
  have pair := ((Conv.arg (glob 77) a).app b).trans
    ((two (L .divmod) (numeral n) (numeral d)).conv.trans (L.division d nz n))
  exact (two (L .quotient) x y).conv.trans ((Conv.arg _ pair).trans (.root .fst))

theorem remainder (a : Denotes D x n) (b : Denotes D y d) (nz : 0 < d) :
    Denotes D (glob 79 ⋆ x ⋆ y) (n%d) := by
  have pair := ((Conv.arg (glob 77) a).app b).trans
    ((two (L .divmod) (numeral n) (numeral d)).conv.trans (L.division d nz n))
  exact (two (L .remainder) x y).conv.trans ((Conv.arg _ pair).trans (.root .snd))

-- A symbolic expression is total even in an unchosen arm. At divisor
-- zero the library resets the second projection on each successor.
-- The separate guard prevents this value from justifying a BIR step.
theorem guarded_rem (a : Denotes D x n) (b : Denotes D y d) :
    Denotes D (glob 79 ⋆ x ⋆ y) (if d = 0 then 0 else n%d) := by
  split
  · subst d
    have pair := ((Conv.arg (glob 77) a).app b).trans
      (two (L .divmod) (numeral n) Z).conv
    refine (two (L .remainder) x y).conv.trans ((Conv.arg _ pair).trans ?_)
    change Denotes D (proj .second N N
      (foldN (andT N N) (mkPair N N Z Z) (divideStep Z) n)) 0
    clear a pair
    induction n with
    | zero => exact (Conv.arg _ (.root .nz)).trans (.root .snd)
    | succ n ih =>
      let prev := foldN (andT N N) (mkPair N N Z Z) (divideStep Z) n
      have e : Conv D (divideStep Z ⋆ numeral n ⋆ prev) (glob 76 ⋆ Z ⋆ prev) :=
        (two (Red.refl (a := divideStep Z)) _ _).conv
      have c := L.lt (m := 1) (.arg S ih) (y := Z) (n := 0) (.refl _)
      refine (Conv.arg _ ((unfold_succ _ _ _ n).conv.trans
        (e.trans ((two (L .advance) _ _).conv.trans (L.choose (andT N N) c _ _))))).trans ?_
      exact .root .snd
  · exact L.remainder a b (Nat.pos_of_ne_zero ‹_›)

theorem fits (a : Denotes D x n) (w : Denotes D width bits) :
    Truth D (lessEq x (glob 45 ⋆ width)) (decide (n < 2 ^ bits)) := by
  have e : (n ≤ 2 ^ bits - 1) = (n < 2 ^ bits) := by
    have := Nat.two_pow_pos bits
    apply propext
    omega
  simpa only [e] using L.le a (L.capacity w)

theorem fits_intro (h : n < 2^bits) :
    Has D (con .refl ⋆ B ⋆ lessEq (numeral n) (glob 45 ⋆ numeral bits))
      (glob 55 ⋆ numeral bits ⋆ numeral n) := by
  have a := L.fits (n := n) (bits := bits) (.refl _) (.refl _)
  rw [decide_eq_true h] at a
  have e := (two (L .fits) (numeral bits) (numeral n)).conv
  exact (L.holds_intro a).cast
    (e.trans (two (L .leType) (numeral n) (glob 45 ⋆ numeral bits)).conv).symm

end Library
end Oath.BIR
