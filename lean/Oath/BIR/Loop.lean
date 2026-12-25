import Oath.BIR.LoopLibrary

/- A single abstract visit is interpreted with an arbitrary smaller
   continuation. Induction on the extracted Nat connects the library's
   recursion to the two finite symbolic walks, then to gas-free BIR. -/
namespace Oath.BIR.Loop
open Term

private def liftArgs (ρ : Nat → Term) := fun i => shift 1 (ρ i)

private theorem sub_lift (ρ : Nat → Term) :
    (fun i => sub (up σ) (liftArgs ρ i)) = liftArgs (fun i => sub σ (ρ i)) := by
  funext i
  simp only [liftArgs,shift,sub_rename,rename_sub]
  rfl

def Body.stepTerm (b : Body) (enc : Encoding) (ρ : Nat → Term) :=
  let A := stateTy b.fields
  lam A (lam (A ⇒' glob 91)
    (b.visit.render enc (liftArgs (liftArgs ρ)) (bindings b.fields ♯1) (some ♯0)))

def Body.family (b : Body) (base : Nat) (enc : Encoding) (ρ : Nat → Term) :=
  let enter := glob (base+1) ⋆ stateTy b.fields ⋆ b.stepTerm enc (liftArgs ρ) ⋆ ♯0
  lam N (b.initial.render enc (liftArgs ρ) emptyBindings (some enter))

theorem Body.sub_stepTerm (b : Body) :
    sub σ (b.stepTerm enc ρ) = b.stepTerm enc (fun i => sub σ (ρ i)) := by
  simp only [stepTerm,sub,sub_stateTy,Tree.sub_render,sub_bindings,sub_lift,Option.map_some,up]
  rfl

theorem Body.sub_family (b : Body) :
    sub σ (b.family base enc ρ) = b.family base enc (fun i => sub σ (ρ i)) := by
  simp only [family,sub,Tree.sub_render,Option.map_some,sub_lift,sub_stepTerm,sub_stateTy,up,N]
  rfl

theorem Body.apply_stepTerm (b : Body) (state more : Term) :
    Conv D (b.stepTerm enc ρ ⋆ state ⋆ more)
      (b.visit.render enc ρ (bindings b.fields state) (some more)) := by
  have undo : (fun i => sub (pushMany [more,state]) (liftArgs (liftArgs ρ) i)) = ρ := by
    funext i
    simp only [liftArgs,shift,sub_rename]
    exact sub_var _
  refine (two (Red.refl (a := b.stepTerm enc ρ)) state more).conv.trans ?_
  rw [Tree.sub_render,sub_bindings,undo]
  exact .refl _

theorem Body.apply_family (b : Body) (k : Nat) :
    Conv D (b.family base enc ρ ⋆ numeral k)
      (b.initial.render enc ρ emptyBindings
        (some (glob (base+1) ⋆ stateTy b.fields ⋆ b.stepTerm enc ρ ⋆ numeral k))) := by
  have undo : (fun i => sub (pushMany [numeral k]) (liftArgs ρ i)) = ρ :=
    funext fun i => inst_shift _ _
  refine (one (Red.refl (a := b.family base enc ρ)) (numeral k)).conv.trans ?_
  simp only [Tree.sub_render,Option.map_some,sub,sub_stateTy,sub_stepTerm,undo]
  exact .refl _

private abbrev lift3 (t : Term) := shift 1 (shift 1 (shift 1 t))

private def rollStep (A f : Term) :=
  lam N (lam (shift 1 A ⇒' glob 91) (lam (shift 1 (shift 1 A)) (lift3 f ⋆ ♯0 ⋆ ♯1)))

private def roll (A f : Term) (k : Nat) :=
  inductionN (shift 1 A ⇒' glob 91) (lam A (glob 97)) (rollStep A f) (numeral k)

private theorem unroll (A f z : Term) (n : Nat) :
    Conv D (roll A f (n+1) ⋆ z) (f ⋆ z ⋆ roll A f n) := by
  have undo : sub (pushMany [z,roll A f n,numeral n]) (lift3 f) = f := by
    simp only [lift3,shift,sub_rename]
    exact sub_var _
  have e : Conv D (roll A f (n+1)) (rollStep A f ⋆ numeral n ⋆ roll A f n) := .root .ns
  refine (e.fn z).trans ((three (Red.refl (a := rollStep A f)) _ _ _).conv.trans ?_)
  simp only [sub,undo]
  exact .refl _

variable {D : Defs} {enc : Encoding}

private theorem visit_denotes (L : Library D) (pins : Pins D base)
    (e : enc.supported D) (args : ∀ i, Denotes D (ρ i) (x i))
    (b : Body) (u : b.visit.uniform b.fields = true) (k : Nat) :
    Continuation D b.fields (some
      (glob (base+1) ⋆ stateTy b.fields ⋆ b.stepTerm enc ρ ⋆ numeral k)) (visits b.visit x k) := by
  let A := stateTy b.fields
  let f := b.stepTerm enc ρ
  have unfoldVisits : Conv D (glob (base+1) ⋆ A ⋆ f ⋆ numeral k) (roll A f k) :=
    (three (pins .visits) A f (numeral k)).conv
  suffices h : Continuation D b.fields (some (roll A f k)) (visits b.visit x k) from
    fun z w read => (unfoldVisits.fn z).trans (h z w read)
  clear unfoldVisits
  induction k with
  | zero =>
    intro z w _
    have zero : Conv D (roll A f 0) (lam A (glob 97)) := .root .nz
    exact (zero.fn z).trans ((Conv.root .beta).trans (L .fault).conv)
  | succ k ih =>
    intro z w read
    refine (unroll A f z k).trans ((b.apply_stepTerm z (roll A f k)).trans ?_)
    exact L.render e args read ih b.visit (fun _ => u)

def Body.uniform (b : Body) :=
  b.initial.uniform b.fields = true ∧ b.visit.uniform b.fields = true

theorem uniform_of_recover (h : recover p mode = some b) : b.uniform := by
  unfold recover at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟩,ok,r⟩ := Option.bind_eq_some_iff.mp h
  cases r
  unfold guard at ok
  split at ok
  · exact Bool.and_eq_true_iff.mp ‹_›
  · contradiction

theorem Body.denotes (b : Body) (L : Library D) (pins : Pins D base) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : b.uniform) :
    Denotation D (b.family base enc ρ) (b.run x) := by
  intro k
  exact (b.apply_family k).trans (L.render e args (empty_reads D)
    (visit_denotes L pins e args b u.2 k) b.initial (fun _ => u.1))

-- A definedness or representation check guards the whole computation,
-- before the preheader and therefore even when the witness is zero.
def Body.check (b : Body) (c : Option Test) := {b with initial := Tree.check c b.initial}

theorem Body.check_uniform (b : Body) (h : b.uniform) (c : Option Test) :
    (b.check c).uniform := by cases c <;> exact h

theorem Body.check_run (b : Body) (c : Option Test) :
    (b.check c).run x k =
      if (c.map (Test.eval x)).getD true then b.run x k else .fault := by
  cases c <;> rfl

theorem executes (recovers : recover p mode = some b)
    (ok : (b.check c).run x k ≠ .fault) :
    ∃ o, Completes p mode x o ∧ o.observe = (b.check c).run x k := by
  rw [Body.check_run] at ok ⊢
  split at ok
  · rw [ite_eq_left ‹_›]
    obtain ⟨o,fin,_,eq⟩ := recover_sound recovers x k ok
    exact ⟨o,completes fin,eq⟩
  · contradiction

theorem normal_execution (r : recover p mode = some b)
    (ok : ((b.check c).run x k).normal = true) :
    Completes p mode x (.normal ((b.check c).run x k).value) := by
  obtain ⟨o,fin,eq⟩ := executes (c := c) (x := x) (k := k) r
    (by intro bad; rw [bad] at ok; contradiction)
  rw [← eq] at ok ⊢
  cases o <;> first | contradiction | exact fin

theorem denied_execution (r : recover p .contract = some b)
    (ok : ((b.check c).run x 0).excluded = true) : Completes p .contract x .denied := by
  obtain ⟨o,fin,eq⟩ := executes (c := c) (x := x) (k := 0) r
    (by intro bad; rw [bad] at ok; contradiction)
  rw [← eq] at ok
  cases o <;> first | contradiction | exact fin

end Oath.BIR.Loop
