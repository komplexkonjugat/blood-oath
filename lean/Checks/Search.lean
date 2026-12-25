import Oath.BIR.SliceEquiv

/- A consumer-side interpretation of the sortedness test and the
   independent linear reference. The definition of linear is an explicit
   pin, even though its slot is inside the mathematical library. -/
namespace Checks.Search
open Oath Oath.Term Oath.BIR Oath.BIR.Slice

def orderedStep :=
  lam N (lam lists (lam (N ⇒' B) (lam N (conjunction (lessEq ♯0 ♯3) (♯1 ⋆ ♯3)))))

def orderedCode := lam lists (fold N (N ⇒' B) (lam N Y) orderedStep ♯0)

def linearCode :=
  lam (univ 0) (lam (♯0 ⇒' B) (lam (listT ♯1)
    (fold ♯2 N Z (lam ♯2 (lam (listT ♯3) (lam N
      (glob 11 ⋆ N ⋆ (♯4 ⋆ ♯2) ⋆ (S ⋆ ♯0) ⋆ Z)))) ♯0)))

def ordered : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, t => decide (t ≤ x) && ordered xs x

theorem ordered_iff (xs : List Nat) (t : Nat) :
    ordered xs t = true ↔ (∀ x ∈ xs, t ≤ x) ∧ xs.Pairwise (· ≤ ·) := by
  induction xs generalizing t with
  | nil => simp [ordered]
  | cons x xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,ih,List.pairwise_cons]
    constructor
    · rintro ⟨le,small,sorted⟩
      refine ⟨?_,small,sorted⟩
      intro y h
      rcases List.mem_cons.mp h with rfl | m
      · exact le
      · exact Nat.le_trans le (small y m)
    · rintro ⟨h,small,sorted⟩
      exact ⟨h _ (by simp),small,sorted⟩

theorem ordered_denotes (l : Pins D) (defn : Red D f orderedCode) (xs : List Nat) :
    Truth D (f ⋆ compactList xs ⋆ Z) (ordered xs 0) := by
  refine ((Conv.arg _ (l.sequence xs)).fn _).trans (((one defn _).conv.fn _).trans ?_)
  let run := fun ys => fold N (N ⇒' B) (lam N Y) orderedStep (quoteList ys)
  suffices ∀ ys t, Truth D (run ys ⋆ numeral t) (ordered ys t) from this xs 0
  intro ys
  induction ys with
  | nil =>
    intro t
    have empty : Conv D (run []) (lam N Y) := .root .lz
    exact (empty.fn _).trans (.root .beta)
  | cons x ys ih =>
    intro t
    have step : Conv D (run (x::ys)) (orderedStep ⋆ numeral x ⋆ quoteList ys ⋆ run ys) := .root .ls
    refine (step.fn _).trans ((four (Red.refl (a := orderedStep)) _ _ _ _).conv.trans ?_)
    exact l.words.base.both (l.words.base.le (m := t) (n := x) (.refl _) (.refl _)) (ih x)

def linearStep (p : Term) :=
  lam N (lam lists (lam N (glob 11 ⋆ N ⋆ (p ⋆ ♯2) ⋆ (S ⋆ ♯0) ⋆ Z)))

theorem linear_denotes (l : Pins D) (defn : Red D f linearCode) (xs : List Nat)
    (closed : Closed p) (den : ∀ x, Truth D (p ⋆ numeral x) (q x)) :
    Denotes D (f ⋆ N ⋆ p ⋆ compactList xs) (xs.takeWhile q).length := by
  refine (Conv.arg _ (l.sequence xs)).trans ((three defn N p _).conv.trans ?_)
  change Denotes D (fold N N Z (linearStep (shift 1 (shift 1 (shift 1 p)))) (quoteList xs)) _
  simp only [shift,closed.rename]
  induction xs with
  | nil => exact .root .lz
  | cons x xs ih =>
    refine (Conv.root .ls).trans ((three (Red.refl (a := linearStep p)) _ _ _).conv.trans ?_)
    simp only [sub,pushMany,push]
    rw [closed _]
    refine (l.words.base.choose N (den x) _ _).trans ?_
    simp only [List.takeWhile_cons]
    split
    · exact .arg S ih
    · exact .refl _

def pass (upper : Bool) (x y : Nat) := if upper then decide (x ≤ y) else decide (x < y)
def cmp (upper : Bool) (x y : Term) := if upper then lessEq x y else below x y

def wordPair (t : Term) := lam lists (lam N t)
def reference (upper : Bool) :=
  wordPair (glob 319 ⋆ N ⋆ lam N (cmp upper ♯0 ♯1) ⋆ ♯1)

def claim (upper : Bool) : Spec :=
  ⟨[.view none,.u32],.u32,395,396,397,if upper then 399 else 398,
   [(319,linearCode),(394,orderedCode),(395,wordPair (within 32 (size ♯1))),
    (396,wordPair (size ♯1)),(397,wordPair (glob 394 ⋆ ♯1 ⋆ Z)),
    (398,reference false),(399,reference true)]⟩

def meaning (upper : Bool) : Meaning :=
  ⟨fun xs => decide ((views xs 0).length < 2^32),fun xs => (views xs 0).length,
   fun xs => ordered (views xs 0) 0,
   fun xs => ((views xs 0).takeWhile fun x => pass upper x (scalars xs 1)).length⟩

theorem reference_denotes (l : Pins D) (defn : Red D (glob 319) linearCode) (upper : Bool)
    (eq : Red D r (reference upper)) (xs : List Nat) (key : Nat) :
    Denotes D (r ⋆ compactList xs ⋆ compact key) (xs.takeWhile (fun x => pass upper x key)).length := by
  let t := lam N (cmp upper ♯0 (compact key))
  have cl : Closed t := by
    intro σ
    cases upper <;> simp only [t,cmp,ite_true,Bool.false_eq_true,ite_false,below,lessEq,N,
      sub,up,sub_compact]
  have den (x) : Truth D (t ⋆ numeral x) (pass upper x key) := by
    refine (Conv.root .beta).trans ?_
    cases upper
    · simp only [inst,cmp,pass,Bool.false_eq_true,ite_false,below,sub,push,sub_compact]
      exact l.words.base.lt (m := x) (.refl _) (l.number key)
    · simp only [inst,cmp,pass,ite_true,lessEq,sub,push,sub_compact]
      exact l.words.base.le (m := x) (.refl _) (l.number key)
  have e : Closed (compact key) := fun _ => sub_compact key
  refine (two eq _ _).conv.trans ?_
  have red := linear_denotes l defn xs cl den
  cases upper <;>
    simp only [cmp,pass,t,ite_true,Bool.false_eq_true,ite_false,below,lessEq,sub,pushMany,push,up,
      shift,e.rename] at * <;> exact red

theorem interprets (upper : Bool) : (claim upper).Interprets (meaning upper) := by
  constructor
  intro D l eq xs ty
  have shape : ∃ ys k, xs = [.view none ys,.u32 k] := by
    simp only [claim,List.map_eq_cons_iff,List.map_eq_nil_iff] at ty
    obtain ⟨a,as,rfl,ha,b,bs,rfl,hb,rfl⟩ := ty
    cases a <;> cases b <;> simp_all [Arg.ty]
  obtain ⟨ys,k,rfl⟩ := shape
  have len := l.length (l.sequence ys)
  refine ⟨(two (eq (395,wordPair (within 32 (size ♯1))) (by simp [claim])) _ _).conv.trans ?_,
    (two (eq (396,wordPair (size ♯1)) (by simp [claim])) _ _).conv.trans len,
    (two (eq (397,wordPair (glob 394 ⋆ ♯1 ⋆ Z)) (by simp [claim])) _ _).conv.trans
      (ordered_denotes l (eq (394,orderedCode) (by simp [claim])) ys),
    reference_denotes l (eq (319,linearCode) (by simp [claim])) upper
      (eq (if upper then 399 else 398,reference upper) (by cases upper <;> simp [claim])) ys k⟩
  exact l.words.base.fits (bits := 32) len (.refl _)

def input (xs : List Nat) (key : Nat) : Inputs := [.view none xs,.u32 key]

def request (upper alt : Bool) : Request :=
  let name := if upper then "upper_bound" else "binary_search"
  let suffix := if alt then "_alt" else ""
  let leaf := if alt then "midpoint_alt" else "midpoint_u32"
  ⟨s!"example:example.{name}{suffix}".toList.map Char.toNat,
    some (s!"example:example.{leaf}".toList.map Char.toNat),input [1,1] 1⟩

theorem safe (upper : Bool) (xs : List Nat) (key : Nat)
    (words : represented xs = true) (len : xs.length < 2^32) (hk : key < 2^32) :
    (meaning upper).safe (input xs key) = true := by
  have size64 : xs.length < 2^64 := Nat.lt_trans len (by decide)
  have arg : Arg.valid (.view none xs) = true := by simp [Arg.valid,words,size64]
  have keyok : Arg.valid (.u32 key) = true := by simp [Arg.valid,hk]
  change ((Arg.valid (.view none xs) && (Arg.valid (.u32 key) && true)) &&
    decide (xs.length < 2^32)) = true
  rw [arg,keyok,decide_eq_true len]
  rfl

def Post (upper : Bool) (xs : List Nat) (key n : Nat) :=
  n ≤ xs.length ∧ (xs.Pairwise (· ≤ ·) → n = (xs.takeWhile fun x => pass upper x key).length)

theorem post (ok : (meaning upper).post (input xs key) n) : Post upper xs key n :=
  ⟨ok.1,fun sorted => ok.2 ((ordered_iff xs 0).mpr ⟨fun _ _ => Nat.zero_le _,sorted⟩)⟩

theorem search (upper : Bool) (ok : checkGraph fuel g = true)
    (valid : (claim upper).validate req bytes g = true) :
    ∃ p, Slice.decode bytes = some p ∧ ∀ xs key, represented xs = true →
      xs.length < 2^32 → key < 2^32 →
      ∃ n, returns p (input xs key) n ∧ Post upper xs key n := by
  obtain ⟨p,h,a⟩ := (claim upper).checkGraph_adequate (interprets upper) ok valid
  refine ⟨p,h,?_⟩
  intro xs key words len hk
  obtain ⟨n,done,hp⟩ := a.point _ rfl (safe upper xs key words len hk)
  exact ⟨n,done,post hp⟩

theorem swap (upper : Bool) (ok : checkGraph fuel g = true)
    (valid : (claim upper).validateSwap a b left right g = true) :
    ∃ p q, Slice.decode left = some p ∧ Slice.decode right = some q ∧
      ∀ xs key, represented xs = true → xs.length < 2^32 → key < 2^32 →
      ∃ n, returns p (input xs key) n ∧ returns q (input xs key) n ∧ Post upper xs key n := by
  obtain ⟨p,q,h,k,u⟩ := (claim upper).checkGraph_substitution (interprets upper) ok valid
  refine ⟨p,q,h,k,?_⟩
  intro xs key words len hk
  obtain ⟨n,hp,hq,hpost⟩ := u.substitute _ rfl (safe upper xs key words len hk)
  exact ⟨n,hp,hq,post hpost⟩

end Checks.Search
