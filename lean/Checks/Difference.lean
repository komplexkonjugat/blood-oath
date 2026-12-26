import Oath.BIR.SliceCounter

/- A consumer of the two-view fragment. Give the specification an
   independent meaning at all represented inputs, then characterize the
   returned index using pointwise lookup, including the end of a prefix. -/
namespace Checks.Difference
open Oath Oath.Term Oath.BIR Oath.BIR.Slice

def common : List Nat → List Nat → Nat
  | [], _ | _::_, [] => 0
  | x::xs, y::ys => if x = y then common xs ys + 1 else 0

def First (a b : List Nat) (i : Nat) :=
  i ≤ min a.length b.length ∧ (∀ j < i, a[j]? = b[j]?) ∧
    (i < min a.length b.length → a[i]? ≠ b[i]?)

theorem first (a b : List Nat) : First a b (common a b) := by
  induction a generalizing b with
  | nil => simp [First,common]
  | cons x xs ih =>
    cases b with
    | nil => simp [First,common]
    | cons y ys =>
      by_cases same : x = y
      · subst y
        obtain ⟨le,earlier,diff⟩ := ih ys
        simp only [First,common,ite_true,List.length_cons]
        refine ⟨by omega,?_,?_⟩
        · rintro (_|j) hj
          · rfl
          · exact earlier j (Nat.lt_of_succ_lt_succ hj)
        · intro inside
          exact diff (by omega)
      · simp [First,common,same]

def inner (x prev : Term) :=
  lam N (lam lists (lam N (glob 11 ⋆ N ⋆ (glob 37 ⋆ x ⋆ ♯2) ⋆ (S ⋆ (prev ⋆ ♯1)) ⋆ Z)))
def step := lam N (lam lists (lam (lists ⇒' N) (lam lists (fold N N Z (inner ♯6 ♯4) ♯0))))
def recursor (xs : Term) := fold N (lists ⇒' N) (lam lists Z) step xs
def bindViews (t : Term) := lam lists (lam lists t)
def shorter := bindViews (glob 11 ⋆ N ⋆ lessEq (size ♯1) (size ♯0) ⋆ size ♯1 ⋆ size ♯0)

def claim : Spec :=
  ⟨[.view none,.view none],.u32,396,395,397,398,
   [(394,lam lists (recursor ♯0)),(395,shorter),(396,bindViews (within 32 (glob 395 ⋆ ♯1 ⋆ ♯0))),
    (397,bindViews Y),(398,bindViews (glob 394 ⋆ ♯1 ⋆ ♯0))]⟩

def limit (xs : Inputs) := min (views xs 0).length (views xs 1).length
def meaning : Meaning :=
  ⟨fun xs => decide (limit xs < 2^32),limit,fun _ => true,fun xs => common (views xs 0) (views xs 1)⟩

theorem common_denotes (l : Pins D) (defn : Red D f (lam lists (recursor ♯0))) (a b : List Nat) :
    Denotes D (f ⋆ compactList a ⋆ compactList b) (common a b) := by
  refine ((Conv.arg _ (l.sequence a)).app (l.sequence b)).trans (((one defn _).conv.fn _).trans ?_)
  change Denotes D (recursor (quoteList a) ⋆ quoteList b) _
  induction a generalizing b with
  | nil =>
    have base : Conv D (recursor (quoteList [])) (lam lists Z) := .root .lz
    exact (base.fn _).trans (.root .beta)
  | cons x xs ih =>
    let prev := recursor (quoteList xs)
    have prevClosed : Closed prev := by
      intro σ
      unfold prev recursor
      simp only [fold,lists,listT,N,Z,step,inner,S,sub,up,quote_closed xs σ]
      rfl
    have outer : Conv D (recursor (quoteList (x::xs))) (step ⋆ numeral x ⋆ quoteList xs ⋆ prev) :=
      .root .ls
    refine (outer.fn _).trans ((four (Red.refl (a := step)) _ _ _ _).conv.trans ?_)
    change Denotes D (fold N N Z (inner (shift 1 (shift 1 (shift 1 (numeral x))))
      (shift 1 (shift 1 (shift 1 prev)))) (quoteList b)) _
    simp only [shift,(numeral_closed x).rename,prevClosed.rename]
    cases b with
    | nil => exact .root .lz
    | cons y ys =>
      refine (Conv.root .ls).trans ((three (Red.refl (a := inner (numeral x) prev)) _ _ _).conv.trans ?_)
      simp only [sub,sub_numeral,pushMany,push]
      rw [prevClosed _]
      refine (l.words.base.choose N (l.words.base.same (m := x) (n := y) (.refl _) (.refl _)) _ _).trans ?_
      by_cases e : x = y
      · simp only [common,e,decide_true,ite_true]
        exact .arg S (ih ys)
      · simp only [common,e,decide_false,Bool.false_eq_true,ite_false]
        exact .refl _

theorem interprets : claim.Interprets meaning := by
  constructor
  intro D l eq xs ty
  have shape : ∃ a b, xs = [.view none a,.view none b] := by
    simp only [claim,List.map_eq_cons_iff,List.map_eq_nil_iff] at ty
    obtain ⟨a,as,rfl,ha,b,bs,rfl,hb,rfl⟩ := ty
    cases a <;> cases b <;> simp_all [Arg.ty]
  obtain ⟨a,b,rfl⟩ := shape
  have m := l.length (l.sequence a)
  have n := l.length (l.sequence b)
  have bound : Denotes D (glob 395 ⋆ compactList a ⋆ compactList b) (min a.length b.length) := by
    refine (two (eq (395,shorter) (by decide)) _ _).conv.trans
      ((l.words.base.choose N (l.words.base.le m n) _ _).trans ?_)
    split
    · rw [Nat.min_eq_left (of_decide_eq_true ‹_›)]
      exact m
    · rw [Nat.min_eq_right (by rename_i h; simp at h; omega)]
      exact n
  exact ⟨(two (eq (396,bindViews (within 32 (glob 395 ⋆ ♯1 ⋆ ♯0))) (by decide)) _ _).conv.trans
      (l.words.base.fits (bits := 32) bound (.refl _)),bound,
    (two (eq (397,bindViews Y) (by decide)) _ _).conv,
    (two (eq (398,bindViews (glob 394 ⋆ ♯1 ⋆ ♯0)) (by decide)) _ _).conv.trans
      (common_denotes l (eq (394,lam lists (recursor ♯0)) (by decide)) a b)⟩

def input (a b : List Nat) : Inputs := [.view none a,.view none b]
def request (bug : Bool) : Request :=
  let suffix := if bug then "_bug" else ""
  ⟨s!"example:example.first_diff{suffix}".toList.map Char.toNat,none,input [1,3] [1,2]⟩

theorem first_diff (ok : checkGraph fuel g = true) (valid : claim.validate req bytes g = true) :
    ∃ p, Slice.decode bytes = some p ∧ ∀ a b, represented a = true → represented b = true →
      a.length < 2^64 → b.length < 2^64 → min a.length b.length < 2^32 →
      ∃ i, returns p (input a b) i ∧ First a b i := by
  obtain ⟨p,h,adequate⟩ := claim.checkGraph_adequate interprets ok valid
  refine ⟨p,h,?_⟩
  intro a b ha hb ma mb small
  have safe : meaning.safe (input a b) = true := by
    change ((Arg.valid (.view none a) && (Arg.valid (.view none b) && true)) &&
      decide (min a.length b.length < 2^32)) = true
    simp [Arg.valid,ha,hb,ma,mb,small]
  obtain ⟨n,done,hp⟩ := adequate.point _ rfl safe
  have e : n = common a b := hp.2 rfl
  exact ⟨n,done,e.symm ▸ first a b⟩

theorem first_diff_bug (ok : checkGraph fuel g = true)
    (valid : claim.validateCounter (request true) (.mismatch 1 2) bytes g steps = true) :
    (∃ p, Slice.decode bytes = some p ∧ returns p (input [1,3] [1,2]) 2 ∧
      ¬ First [1,3] [1,2] 2) ∧
    ∀ r k candidate, checkGraph k candidate = true → claim.validate r bytes candidate = false := by
  obtain ⟨⟨p,h,_,done,_⟩,refusal⟩ := claim.checkGraph_refutes interprets ok valid
  refine ⟨⟨p,h,done,?_⟩,refusal⟩
  intro result
  have wrong := result.2.1 1 (by decide)
  contradiction

end Checks.Difference
