import Oath.BIR.StructuredSimulation
import Oath.BIR.Loop

/- The same fuel binder is visible under every visit. State and `more`
   introduce two binders per preheader. All continuations in scope move
   under both binders, independently of the shape of the new product. -/
namespace Oath.BIR.Structured
open Term

private def liftTwo (t : Term) := shift 1 (shift 1 t)
private def under (κ : Env Term) (key : Key) :=
  install (fun i => liftTwo (κ i)) key ♯0

private def empty : Env Term := fun key => lam (Loop.stateTy key.2) (glob 97)

def Path.render (base : Nat) (enc : Encoding) (ρ : Nat → Term) (k : Term)
    (φ : Bindings) (κ : Env Term) : Path → Term
  | .returned a => glob 95 ⋆ a.render enc ρ φ
  | .denied => glob 96
  | .fault => glob 97
  | .guard c t => glob 99 ⋆ c.render enc ρ φ ⋆ t.render base enc ρ k φ κ
  | .branch c t f =>
    glob 98 ⋆ c.render enc ρ φ ⋆ t.render base enc ρ k φ κ ⋆ f.render base enc ρ k φ κ
  | .back plan xs => κ (plan,schema xs) ⋆ Loop.tuple (Cell.render enc ρ φ) xs
  | .enter plan xs t =>
    let fs := schema xs
    let A := Loop.stateTy fs
    let step := lam A (lam (A ⇒' glob 91) (t.render base enc (fun i => liftTwo (ρ i))
      (liftTwo k) (Loop.bindings fs ♯1) (under κ (plan,fs))))
    glob (base+1) ⋆ A ⋆ step ⋆ k ⋆ Loop.tuple (Cell.render enc ρ φ) xs

def Path.family (t : Path) (base : Nat) (enc : Encoding) (ρ : Nat → Term) :=
  lam N (t.render base enc (fun i => shift 1 (ρ i)) ♯0 emptyBindings empty)

private theorem sub_shift (σ : Nat → Term) (t : Term) :
    sub (up σ) (shift 1 t) = shift 1 (sub σ t) := by
  simp only [shift,sub_rename,rename_sub]
  rfl

private theorem sub_lift (σ : Nat → Term) (t : Term) :
    sub (up (up σ)) (liftTwo t) = liftTwo (sub σ t) := by
  rw [liftTwo,sub_shift,sub_shift]
  rfl

private theorem sub_under (σ : Nat → Term) (κ : Env Term) (key : Key) :
    (fun i => sub (up (up σ)) (under κ key i)) = under (fun i => sub σ (κ i)) key := by
  funext i
  unfold under install
  split
  · rfl
  · exact sub_lift _ _

theorem Path.sub_render (t : Path) :
    sub σ (t.render base enc ρ k φ κ) = t.render base enc (fun i => sub σ (ρ i))
      (sub σ k) (substBindings σ φ) (fun key => sub σ (κ key)) := by
  induction t generalizing σ ρ k φ κ with
  | enter plan xs t ih =>
    simp only [render,sub,Loop.sub_stateTy,Loop.sub_tuple (fun c => Cell.sub_render c),ih,
      Loop.sub_bindings,sub_under,sub_lift]
    rfl
  | back =>
    simp only [render,sub,Loop.sub_tuple (fun c => Cell.sub_render c)]
  | _ => simp only [render,sub,Expr.sub_render,Test.sub_render, *]

theorem Path.sub_family (t : Path) :
    sub σ (t.family base enc ρ) = t.family base enc (fun i => sub σ (ρ i)) := by
  simp only [family,sub,sub_render,empty,Loop.sub_stateTy,sub_shift,N]
  rfl

private theorem undo (z more t : Term) :
    sub (pushMany [more,z]) (liftTwo t) = t := by
  simp only [liftTwo,shift,sub_rename]
  exact sub_var _

private theorem open_under (z more : Term) (κ : Env Term) (key : Key) :
    (fun i => sub (pushMany [more,z]) (under κ key i)) = install κ key more := by
  funext i
  unfold under install
  split
  · rfl
  · exact undo _ _ _

private theorem apply_step (t : Path) (key : Key) (z more : Term) :
    let A := Loop.stateTy key.2
    let step := lam A (lam (A ⇒' glob 91) (t.render base enc (fun i => liftTwo (ρ i))
      (liftTwo k) (Loop.bindings key.2 ♯1) (under κ key)))
    Conv D (step ⋆ z ⋆ more)
      (t.render base enc ρ k (Loop.bindings key.2 z) (install κ key more)) := by
  intro A step
  refine (two (Red.refl (a := step)) z more).conv.trans ?_
  rw [Path.sub_render,Loop.sub_bindings,open_under]
  simp only [undo]
  exact .refl _

def Continues (D : Defs) (κ : Env Term) (env : Env Resume) :=
  ∀ key, Continuation D key.2 (some (κ key)) (env key)

private theorem Continues.push (h : Continues D κ env)
    (a : Continuation D key.2 (some v) more) :
    Continues D (install κ key v) (install env key more) := by
  intro i
  unfold install
  split
  · subst i; exact a
  · exact h i

variable {D : Defs} {enc : Encoding} {ρ : Nat → Term} {x : Nat → Nat}

private theorem iterate_denotes (L : Library D) (pins : Loop.Pins D base)
    (fs : Fields) (step : Term) (body : Resume → Resume)
    (act : ∀ more r, Continuation D fs (some more) r →
      ∀ z w, Reads D (Loop.bindings fs z) w → Conv D (step ⋆ z ⋆ more) (body r w).pack)
    (n : Nat) :
    Continuation D fs (some (glob (base+1) ⋆ Loop.stateTy fs ⋆ step ⋆ numeral n))
      (iterate body n) := by
  let A := Loop.stateTy fs
  have expand : Conv D (glob (base+1) ⋆ A ⋆ step ⋆ numeral n) (Loop.roll A step n) :=
    (three (pins .visits) A step (numeral n)).conv
  suffices h : Continuation D fs (some (Loop.roll A step n)) (iterate body n) from
    fun z w read => (expand.fn z).trans (h z w read)
  clear expand
  induction n with
  | zero =>
    intro z w _
    have zero : Conv D (Loop.roll A step 0) (lam A (glob 97)) := .root .nz
    exact (zero.fn z).trans ((Conv.root .beta).trans (L .fault).conv)
  | succ n ih =>
    intro z w read
    exact (Loop.unroll A step z n).trans (act _ _ ih z w read)

theorem Path.render_denotes (t : Path) (L : Library D) (pins : Loop.Pins D base)
    (e : enc.supported D) (args : ∀ i, Denotes D (ρ i) (x i))
    (s : Reads D φ w) (r : Continues D κ env) (fuel : Nat) :
    Conv D (t.render base enc ρ (numeral fuel) φ κ) (t.eval x fuel w env).pack := by
  induction t generalizing φ w κ env with
  | returned a => exact (Conv.arg _ (L.expr e args s a)).trans (one (L .returned) _).conv
  | denied => exact (L .denied).conv
  | fault => exact (L .fault).conv
  | guard c t ih =>
    rw [render,eval]
    refine (two (L .guard) _ _).conv.trans
      ((L.branch (L.condition e args s c) _ (glob 97)).trans ?_)
    cases c.atState x w
    · exact (L .fault).conv
    · exact ih s r
  | branch c t f ih jh =>
    rw [render,eval]
    refine (L.branch (L.condition e args s c) _ _).trans ?_
    cases c.atState x w
    · exact jh s r
    · exact ih s r
  | back plan xs =>
    apply r (plan,schema xs)
    apply Loop.tuple_reads _ (.refl _)
    intro a
    cases a with
    | num v => exact L.expr e args s v
    | bit b => exact L.condition e args s b
  | enter plan xs t ih =>
    let key : Key := (plan,schema xs)
    let body := fun more v => t.eval x fuel v (install env key more)
    let A := Loop.stateTy key.2
    let step := lam A (lam (A ⇒' glob 91) (t.render base enc (fun i => liftTwo (ρ i))
      (liftTwo (numeral fuel)) (Loop.bindings key.2 ♯1) (under κ key)))
    have act : ∀ more g, Continuation D key.2 (some more) g → ∀ z v,
        Reads D (Loop.bindings key.2 z) v → Conv D (step ⋆ z ⋆ more) (body g v).pack := by
      intro more g cont z v read
      exact (apply_step t key z more).trans (ih read (r.push cont))
    apply iterate_denotes L pins key.2 step body act fuel
    apply Loop.tuple_reads _ (.refl _)
    intro a
    cases a with
    | num v => exact L.expr e args s v
    | bit b => exact L.condition e args s b

theorem Path.denotes (t : Path) (L : Library D) (pins : Loop.Pins D base)
    (e : enc.supported D) (args : ∀ i, Denotes D (ρ i) (x i)) :
    Loop.Denotation D (t.family base enc ρ) (t.run x) := by
  intro k
  have restore : (fun i => sub (pushMany [numeral k]) (shift 1 (ρ i))) = ρ :=
    funext fun _ => inst_shift _ _
  refine (one (Red.refl (a := t.family base enc ρ)) (numeral k)).conv.trans ?_
  rw [sub_render,restore]
  have nil : Continues D empty (fun _ _ => .fault) :=
    fun _ _ _ _ => (Conv.root .beta).trans (L .fault).conv
  simp only [empty,sub,Loop.sub_stateTy]
  exact t.render_denotes L pins e args (empty_reads D) nil k

end Oath.BIR.Structured
