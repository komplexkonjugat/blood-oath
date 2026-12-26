import Oath.BIR.SliceLibrary
import Oath.BIR.SliceSimulation

/- A symbolic bind names a term in the existing environment. In addition
   to any uses of that term we emit the mandatory check at the instruction
   itself. In particular a dead result never erases a read or a call. -/
namespace Oath.BIR.Slice
open Term

abbrev enc := Encoding.compact 0
abbrev Terms := Nat → Term

def Effect.value (v : Terms) (f : Term) (ρ : Terms) (φ : Bindings) : Effect → Term
  | .literal n => compact n
  | .length s => size (v s)
  | .trunc a => glob 387 ⋆ a.render enc ρ φ
  | .read s i _ => glob 386 ⋆ v s ⋆ i.render enc ρ φ
  | .call a b => glob 94 ⋆ (f ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ)

def readTest (xs i : Term) (b : Bounds) :=
  let valid := below i (size xs)
  match b with
  | .indexMax m => conjunction (lessEq i (compact m)) valid
  | _ => valid

def callTest (f a b : Term) :=
  conjunction (conjunction (within 32 a) (within 32 b)) (conjunction (below a b) (glob 92 ⋆ (f ⋆ a ⋆ b)))

def Effect.protect (v : Terms) (f : Term) (ρ : Terms) (φ : Bindings) (rest : Term) : Effect → Term
  | .read s i b => glob 99 ⋆ readTest (v s) (i.render enc ρ φ) b ⋆ rest
  | .call a b => glob 99 ⋆ callTest f (a.render enc ρ φ) (b.render enc ρ φ) ⋆ rest
  | _ => rest

def Path.render (v : Terms) (f : Term) (ρ : Terms) (φ : Bindings) (κ : Term) : Path → Term
  | .returned a => glob 95 ⋆ a.render enc ρ φ
  | .resume ts => κ ⋆ Loop.tuple (Cell.render enc ρ φ) ts
  | .fault => glob 97
  | .guard c t => glob 99 ⋆ c.render enc ρ φ ⋆ t.render v f ρ φ κ
  | .branch c t u => glob 98 ⋆ c.render enc ρ φ ⋆ t.render v f ρ φ κ ⋆ u.render v f ρ φ κ
  | .bind op t => op.protect v f ρ φ (t.render v f (Calls.extend (op.value v f ρ φ) Z ρ) φ κ)

def replace (σ ρ : Terms) : Terms := fun i => sub σ (ρ i)

theorem sub_readTest (b : Bounds) :
    sub σ (readTest xs i b) = readTest (sub σ xs) (sub σ i) b := by
  cases b <;> simp only [readTest,conjunction,lessEq,below,size,sub,sub_compact,N]

theorem Effect.sub_value (e : Effect) :
    sub σ (e.value v f ρ φ) =
      e.value (replace σ v) (sub σ f) (replace σ ρ) (substBindings σ φ) := by
  cases e <;> simp only [value,sub_compact,replace,Expr.sub_render,size,N,sub] <;> rfl

theorem Effect.sub_protect (e : Effect) :
    sub σ (e.protect v f ρ φ a) =
      e.protect (replace σ v) (sub σ f) (replace σ ρ) (substBindings σ φ) (sub σ a) := by
  cases e <;> simp only [protect,sub,sub_readTest,Expr.sub_render,callTest,conjunction,within,
    lessEq,below,cap,sub_numeral,replace] <;> rfl

theorem sub_extend : replace σ (Calls.extend a Z ρ) = Calls.extend (sub σ a) Z (replace σ ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem Path.sub_render (t : Path) :
    sub σ (t.render v f ρ φ κ) =
      t.render (replace σ v) (sub σ f) (replace σ ρ) (substBindings σ φ) (sub σ κ) := by
  induction t generalizing ρ with
  | resume xs =>
    exact congrArg (Term.app _) (Loop.sub_tuple (fun c => Cell.sub_render c) xs)
  | bind op t ih =>
    simp only [render,Effect.sub_protect,ih,sub_extend,Effect.sub_value]
  | _ => simp only [render,sub,Expr.sub_render,Test.sub_render, *] <;> rfl

def Represents (D : Defs) (v : Terms) (xs : Views) := ∀ i, Conv D (v i) (quoteList (xs i))
def Computes (D : Defs) (f : Term) (call : Oracle) :=
  ∀ a b i j, Denotes D a i → Denotes D b j → Conv D (f ⋆ a ⋆ b) (call i j).pack

variable {D : Defs} {v ρ : Terms} {xs : Views} {call : Oracle}

theorem Pins.guard (l : Pins D) (p : Truth D c b) (t : Term) :
    Conv D (glob 99 ⋆ c ⋆ t) (if b then t else Result.fault.pack) := by
  refine (two (l.words.base .guard) _ _).conv.trans ((l.words.base.branch p t (glob 97)).trans ?_)
  cases b
  · exact (l.words.base .fault).conv
  · exact .refl _

theorem Pins.readTest (l : Pins D) (a : Conv D z (quoteList ys)) (i : Denotes D u j) (b : Bounds) :
    Truth D (Slice.readTest z u b) (permits j b && decide (j < ys.length)) := by
  have valid := l.words.base.lt i (l.length a)
  cases b with
  | checked | proved => exact valid
  | indexMax m => exact l.words.base.both (l.words.base.le i (l.number m)) valid

theorem Pins.callTest (l : Pins D) (calls : Computes D f call)
    (a : Denotes D u i) (b : Denotes D z j) :
    Truth D (Slice.callTest f u z)
      ((decide (i < 2^32) && decide (j < 2^32)) && (decide (i < j) && (call i j).normal)) :=
  l.words.base.both (l.words.base.both (l.words.base.fits a (.refl _)) (l.words.base.fits b (.refl _)))
    (l.words.base.both (l.words.base.lt a b) (l.words.base.normal (calls _ _ _ _ a b)))

theorem Effect.denotes (l : Pins D) (views : Represents D v xs) (calls : Computes D f call)
    (args : ∀ i, Denotes D (ρ i) (x i)) (state : Reads D φ w)
    (e : Effect) (rest : Term) (r : Nat → Result)
    (ih : ∀ n, Denotes D (e.value v f ρ φ) n → Conv D rest (r n).pack) :
    Conv D (e.protect v f ρ φ rest)
      (match e.eval xs call x w with | none => Result.fault.pack | some n => (r n).pack) := by
  have val := l.words.base.expr l.supported args state
  cases e with
  | literal n => exact ih n (l.number n)
  | length s => exact ih _ (l.length (views s))
  | trunc a => exact ih _ (l.trunc (val a))
  | read s i b =>
    refine (l.guard (l.readTest (views s) (val i) b) rest).trans ?_
    simp only [eval]
    split
    · rename_i valid
      obtain ⟨perm,ok⟩ := Bool.and_eq_true_iff.mp valid
      have h := List.getElem?_eq_getElem (of_decide_eq_true ok)
      rw [ite_eq_left perm,h]
      exact ih _ (l.read (views s) (val i) h)
    · rename_i invalid
      by_cases perm : permits (i.atState x w) b = true
      · rw [ite_eq_left perm]
        have bad : ¬ i.atState x w < (xs s).length := fun h =>
          invalid (Bool.and_eq_true_iff.mpr ⟨perm,decide_eq_true h⟩)
        rw [List.getElem?_eq_none (Nat.le_of_not_lt bad)]
      · rw [ite_eq_right perm]
  | call a b =>
    refine (l.guard (l.callTest calls (val a) (val b)) rest).trans ?_
    have result := l.words.base.value (calls _ _ _ _ (val a) (val b))
    simp only [eval,Bool.and_eq_true,decide_eq_true_eq]
    by_cases valid : a.atState x w < 2^32 ∧ b.atState x w < 2^32 ∧ a.atState x w < b.atState x w
    · rw [ite_eq_left valid]
      cases u : call (a.atState x w) (b.atState x w) <;> rw [u] at result
      all_goals
        simp only [valid.1,valid.2.1,valid.2.2,Result.normal,Bool.false_eq_true,true_and,
          ite_true,ite_false]
        first | exact .refl _ | exact ih _ result
    · rw [ite_eq_right valid,ite_eq_right (fun h => valid ⟨h.1.1,h.1.2,h.2.1⟩)]

theorem Path.denotes (l : Pins D) (views : Represents D v xs) (calls : Computes D f call)
    (args : ∀ i, Denotes D (ρ i) (x i)) (state : Reads D φ w)
    (next : Continuation D fs (some κ) k)
    (t : Path) (ok : t.uniform fs = true) :
    Conv D (t.render v f ρ φ κ) (t.run xs call x w k).pack := by
  induction t generalizing ρ x with
  | returned a =>
    exact (Conv.arg _ (l.words.base.expr l.supported args state a)).trans
      (one (l.words.base .returned) _).conv
  | resume ts =>
    have shape : schema ts = fs := of_decide_eq_true ok
    subst fs
    apply next
    apply Loop.tuple_reads _ (.refl _)
    intro a
    cases a with
    | num u => exact l.words.base.expr l.supported args state u
    | bit c => exact l.words.base.condition l.supported args state c
  | fault => exact (l.words.base .fault).conv
  | guard c t ih =>
    rw [render,run]
    refine (l.guard (l.words.base.condition l.supported args state c) _).trans ?_
    cases c.atState x w
    · exact .refl _
    · exact ih args ok
  | branch c t u ih jh =>
    rw [render,run]
    refine (l.words.base.branch (l.words.base.condition l.supported args state c) _ _).trans ?_
    cases c.atState x w
    · exact jh args (Bool.and_eq_true_iff.mp ok).2
    · exact ih args (Bool.and_eq_true_iff.mp ok).1
  | bind op t ih =>
    rw [render,run]
    refine (op.denotes l views calls args state _
      (fun n => t.run xs call (Calls.extend n 0 x) w k) ?_).trans ?_
    · intro n h
      apply ih _ ok
      intro i
      cases i with
      | zero => exact h
      | succ i => cases i with
        | zero => exact .refl _
        | succ i => exact args i
    · cases op.eval xs call x w <;> exact .refl _

def lift (ρ : Terms) := fun i => shift 1 (ρ i)

theorem sub_lift (t : Term) : sub (up σ) (shift 1 t) = shift 1 (sub σ t) := by
  simp only [shift,sub_rename,rename_sub]
  rfl

theorem replace_lift (ρ : Terms) : replace (up σ) (lift ρ) = lift (replace σ ρ) :=
  funext fun _ => sub_lift _

namespace Body
open Loop (stateTy bindings)

def stepTerm (b : Body) (v : Terms) (f : Term) (ρ : Terms) :=
  let A := stateTy b.fields
  lam A (lam (A ⇒' glob 91)
    (b.visit.render (lift (lift v)) (shift 1 (shift 1 f)) (lift (lift ρ)) (bindings b.fields ♯1) ♯0))

def family (b : Body) (v : Terms) (f : Term) (ρ : Terms) :=
  let enter := glob 203 ⋆ stateTy b.fields ⋆ b.stepTerm (lift v) (shift 1 f) (lift ρ) ⋆ ♯0
  lam N (b.initial.render (lift v) (shift 1 f) (lift ρ) emptyBindings enter)

theorem sub_stepTerm (b : Body) :
    sub σ (b.stepTerm v f ρ) = b.stepTerm (replace σ v) (sub σ f) (replace σ ρ) := by
  simp only [stepTerm,sub,Loop.sub_stateTy,Path.sub_render,Loop.sub_bindings,replace_lift,sub_lift,up]
  rfl

theorem sub_family (b : Body) :
    sub σ (b.family v f ρ) = b.family (replace σ v) (sub σ f) (replace σ ρ) := by
  simp only [family,sub,Path.sub_render,replace_lift,sub_lift,sub_stepTerm,Loop.sub_stateTy,up,N]
  rfl

theorem apply_stepTerm (b : Body) (state more : Term) :
    Conv D (b.stepTerm v f ρ ⋆ state ⋆ more)
      (b.visit.render v f ρ (bindings b.fields state) more) := by
  have undo (t : Term) : sub (pushMany [more,state]) (shift 1 (shift 1 t)) = t := by
    simp only [shift,sub_rename]
    exact sub_var _
  have args (z : Terms) : replace (pushMany [more,state]) (lift (lift z)) = z :=
    funext fun _ => undo _
  refine (two (Red.refl (a := b.stepTerm v f ρ)) state more).conv.trans ?_
  rw [Path.sub_render,Loop.sub_bindings,args,args,undo]
  exact .refl _

theorem apply_family (b : Body) (k : Nat) :
    Conv D (b.family v f ρ ⋆ numeral k)
      (b.initial.render v f ρ emptyBindings (glob 203 ⋆ stateTy b.fields ⋆ b.stepTerm v f ρ ⋆ numeral k)) := by
  have undo (z : Terms) : replace (pushMany [numeral k]) (lift z) = z :=
    funext fun _ => inst_shift _ _
  have eq : sub (pushMany [numeral k]) (shift 1 f) = f := inst_shift _ _
  refine (one (Red.refl (a := b.family v f ρ)) (numeral k)).conv.trans ?_
  simp only [Path.sub_render,sub,Loop.sub_stateTy,sub_stepTerm,undo,eq]
  exact .refl _

theorem denotes (b : Body) (l : Pins D) (views : Represents D v xs) (calls : Computes D f call)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : b.uniform) :
    Loop.Denotation D (b.family v f ρ) (b.run xs call x) := by
  intro k
  refine (b.apply_family k).trans (b.initial.denotes l views calls args (empty_reads D) ?_ u.1)
  let A := stateTy b.fields
  let step := b.stepTerm v f ρ
  have expand : Conv D (glob 203 ⋆ A ⋆ step ⋆ numeral k) (Loop.roll A step k) :=
    (three (l.loop .visits) A step (numeral k)).conv
  suffices h : Continuation D b.fields (some (Loop.roll A step k)) (visits b.visit xs call x k)
      from fun z w read => (expand.fn z).trans (h z w read)
  clear expand
  induction k with
  | zero =>
    intro z w _
    have zero : Conv D (Loop.roll A step 0) (lam A (glob 97)) := .root .nz
    exact (zero.fn z).trans ((Conv.root .beta).trans (l.words.base .fault).conv)
  | succ k ih =>
    intro z w read
    refine (Loop.unroll A step z k).trans ((b.apply_stepTerm z (Loop.roll A step k)).trans ?_)
    exact b.visit.denotes l views calls args read ih u.2

end Body
end Oath.BIR.Slice
