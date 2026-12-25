import Oath.BIR.CallLibrary
import Oath.BIR.CallSimulation

/- The result type of a recursive call is fixed for the whole program.
   The entry returns a Run, while internal paths return Outcome(R). A
   failed call discards the continuation in both interpretations. -/
namespace Oath.BIR.Calls
open Term

def Answer.pack (pair inner : Bool) (a : Answer) :=
  if inner then
    match a with
    | .ok x y => mkPair B (resultTy pair) Y (payload pair (numeral x) (numeral y))
    | _ => mkPair B (resultTy pair) F (payload pair Z Z)
  else a.observe.pack

def Smaller (D : Defs) (pair : Bool) (f : Term) (more : Nat → Answer) :=
  ∀ x n, Denotes D x n → Conv D (f ⋆ x) ((more n).pack pair true)

private theorem payload_conv (pair : Bool) (a : Conv D x u) (b : Conv D y v) :
    Conv D (payload pair x y) (payload pair u v) := by
  cases pair
  · exact a
  · exact (Conv.arg _ a).app b

private theorem args_bound (args : ∀ i, Denotes D (ρ i) (x i)) (pair : Bool) (a b : Nat) :
    ∀ i, Denotes D (bound pair (payload pair (numeral a) (numeral b)) ρ i)
      (extend a (if pair then b else 0) x i) := by
  intro i
  cases i with
  | zero =>
    cases pair
    · exact .refl _
    · exact .root .fst
  | succ i =>
    cases i with
    | zero =>
      cases pair
      · exact .refl _
      · exact .root .snd
    | succ i => exact args i

variable {D : Defs} {base : Nat} {enc : Encoding}

private theorem abort_conv (pins : Pins D base) (pair : Bool) :
    Conv D (glob (base+2) ⋆ resultTy pair ⋆ payload pair Z Z) (Answer.fault.pack pair true) := by
  cases pair <;> exact (two (pins .abort) _ _).conv

private theorem select_conv (L : Library D) (pins : Pins D base) (pair inner : Bool)
    (h : Truth D c b) (t f : Term) :
    Conv D (select base pair inner c t f) (if b then t else f) := by
  cases inner
  · exact L.branch h t f
  · exact (four (pins .select) _ _ _ _).conv.trans (L.choose _ h t f)

private theorem require_conv (L : Library D) (pins : Pins D base) (pair inner : Bool)
    (h : Truth D c b) (t : Term) :
    Conv D (require base pair inner c t) (if b then t else Answer.fault.pack pair inner) := by
  cases inner
  · refine (two (L .guard) c t).conv.trans ((L.branch h t (glob 97)).trans ?_)
    cases b
    · exact (L .fault).conv
    · exact .refl _
  · let z := payload pair Z Z
    refine (four (pins .require) (resultTy pair) z c t).conv.trans
      ((select_conv L pins pair true h t (glob (base+2) ⋆ resultTy pair ⋆ z)).trans ?_)
    cases b
    · exact abort_conv pins pair
    · exact .refl _

private theorem invoke_conv (L : Library D) (pins : Pins D base) (pair inner : Bool)
    (h : Conv D u (mkPair B (resultTy pair) (boolean b) v)) (t : Term) :
    Conv D (invoke base pair inner u t)
      (if b then t ⋆ v else Answer.fault.pack pair inner) := by
  let R := resultTy pair
  have fst : Truth D (proj .first B R u) b := (Conv.arg _ h).trans (.root .fst)
  have snd : Conv D (proj .second B R u) v := (Conv.arg _ h).trans (.root .snd)
  have expand : Conv D (invoke base pair inner u t)
      (require base pair inner (proj .first B R u) (t ⋆ proj .second B R u)) := by
    cases pair <;> cases inner
    all_goals first | exact (three (pins .invoke) _ _ _).conv | exact (four (pins .bind) _ _ _ _).conv
  refine expand.trans ((require_conv L pins pair inner fst _).trans ?_)
  cases b
  · exact .refl _
  · exact Conv.arg t snd

theorem Path.denotes (L : Library D) (pins : Pins D base) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (calls : Smaller D pair f more)
    (t : Path) (inner : Bool) :
    Conv D (t.render base pair inner enc ρ f) ((t.run pair x more).pack pair inner) := by
  induction t generalizing ρ x with
  | yield a b =>
    have v := L.expr e args (empty_reads D) a
    cases inner
    · exact (Conv.arg _ v).trans (one (L .returned) _).conv
    · refine (Conv.arg _ (payload_conv pair v (L.expr e args (empty_reads D) b))).trans ?_
      cases pair <;> exact (two (pins .yield) _ _).conv
  | denied =>
    cases inner
    · exact (L .denied).conv
    · exact abort_conv pins pair
  | fault =>
    cases inner
    · exact (L .fault).conv
    · exact abort_conv pins pair
  | guard c t ih =>
    rw [render,run]
    refine (require_conv L pins pair inner (L.test e args c) _).trans ?_
    cases c.eval x
    · exact .refl _
    · exact ih args
  | branch c t f ih jh =>
    rw [render,run]
    refine (select_conv L pins pair inner (L.test e args c) _ _).trans ?_
    cases c.eval x
    · exact jh args
    · exact ih args
  | call a next ih =>
    rw [render,run]
    have out := calls _ _ (L.expr e args (empty_reads D) a)
    cases r : more (a.atState x emptyValues) with
    | denied | fault =>
      rw [r] at out
      exact invoke_conv L pins pair inner (b := false) (v := payload pair Z Z) out _
    | ok u v =>
      rw [r] at out
      let val := payload pair (numeral u) (numeral v)
      exact (invoke_conv L pins pair inner (b := true) (v := val) out _).trans
        ((apply_next next val).trans (ih (args_bound args pair u v)))

-- Use the very eliminator exposed by the checked recur definition.
-- The three local binders are the predecessor, smaller function and input.
private def rollStep (R f : Term) :=
  lam N (lam R (lam N (shift 1 (shift 1 (shift 1 f)) ⋆ ♯0 ⋆ ♯1)))

private def roll (base : Nat) (pair : Bool) (f : Term) (k : Nat) :=
  let R := fnTy base pair
  inductionN R (lam N (glob (base+2) ⋆ resultTy pair ⋆ payload pair Z Z))
    (rollStep R f) (numeral k)

private theorem unroll (base : Nat) (pair : Bool) (f z : Term) (n : Nat) :
    Conv D (roll base pair f (n+1) ⋆ z) (f ⋆ z ⋆ roll base pair f n) := by
  let step := rollStep (fnTy base pair) f
  have undo : sub (pushMany [z,roll base pair f n,numeral n]) (shift 1 (shift 1 (shift 1 f))) = f := by
    simp only [shift,sub_rename]
    exact sub_var _
  have eq : Conv D (roll base pair f (n+1)) (step ⋆ numeral n ⋆ roll base pair f n) := .root .ns
  refine (eq.fn z).trans ((three (Red.refl (a := step)) _ _ _).conv.trans ?_)
  simp only [sub,undo]
  exact .refl _

private theorem recur_denotes (L : Library D) (pins : Pins D base) (e : enc.supported D)
    (b : Body) (k : Nat) :
    Smaller D b.pair
      (glob (base+8) ⋆ resultTy b.pair ⋆ payload b.pair Z Z ⋆ b.stepTerm base enc ⋆ numeral k)
      (recur b.pair b.step k) := by
  let f := b.stepTerm base enc
  have expand (pair : Bool) : Conv D
      (glob (base+8) ⋆ resultTy pair ⋆ payload pair Z Z ⋆ f ⋆ numeral k)
      (roll base pair f k) := by
    cases pair <;> exact (four (pins .recur) _ _ _ _).conv
  suffices Smaller D b.pair (roll base b.pair f k) (recur b.pair b.step k) from
    fun x n h => ((expand _).fn x).trans (this x n h)
  clear expand
  induction k with
  | zero =>
    intro x n _
    have eq : Conv D (roll base b.pair f 0)
        (lam N (glob (base+2) ⋆ resultTy b.pair ⋆ payload b.pair Z Z)) := .root .nz
    refine (eq.fn x).trans ((Conv.root .beta).trans ?_)
    simp only [inst,sub,sub_type,sub_payload,Z]
    exact abort_conv pins b.pair
  | succ k ih =>
    intro x n h
    refine (unroll _ _ _ _ _).trans ((b.apply_step x (roll base b.pair f k)).trans ?_)
    exact b.step.denotes L pins e (fun _ => h) ih true

theorem Body.denotes (b : Body) (L : Library D) (pins : Pins D base) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) :
    Loop.Denotation D (b.family base enc ρ) (b.run x) := by
  intro k
  have eq : Conv D (b.withDepth base enc ρ (numeral k))
      (b.entry.run b.pair x (recur b.pair b.step k)).observe.pack := by
    exact ((four (pins .withDepth) _ _ _ _).betaMany _).conv.trans
      ((b.apply_entry _).trans (b.entry.denotes L pins e args (recur_denotes L pins e b k) false))
  refine (b.apply_family _).trans ?_
  rw [run]
  cases b.pre with
  | none => exact eq
  | some c =>
    refine (require_conv L pins b.pair false (L.test e args c) _).trans ?_
    change Conv D (if c.eval x then b.withDepth base enc ρ (numeral k) else Result.fault.pack)
      (if c.eval x then (b.entry.run b.pair x (recur b.pair b.step k)).observe else Result.fault).pack
    cases c.eval x
    · exact .refl _
    · exact eq

theorem normal_execution (r : recover p mode = some b)
    (ok : ((b.check c).run x k).normal = true) :
    Completes p mode x (.normal ((b.check c).run x k).value) := by
  obtain ⟨o,fin,eq⟩ := recover_sound (c := c) (x := x) (k := k) r
    (by intro bad; rw [bad] at ok; contradiction)
  rw [← eq] at ok ⊢
  cases o <;> first | contradiction | exact completes fin

theorem denied_execution (r : recover p .contract = some b)
    (ok : ((b.check c).run x 0).excluded = true) :
    Completes p .contract x .denied := by
  obtain ⟨o,fin,eq⟩ := recover_sound (c := c) (x := x) (k := 0) r
    (by intro bad; rw [bad] at ok; contradiction)
  rw [← eq] at ok
  cases o <;> first | contradiction | exact completes fin

end Oath.BIR.Calls
