import Oath.BIR.LoopLibrary
import Oath.BIR.Calls

/- Pin the transparent part of the recursion extension after relocation.
   The prefix before this segment has 219 declarations for contracts
   and 221 for the two-definition frozen interface. -/
namespace Oath.BIR.Calls
open Term Model

inductive Pin where
  | outcome | yield | abort | select | require | bind | invoke | body | recur | withDepth
  deriving DecidableEq, Repr

def Pin.all : List Pin :=
  [.outcome,.yield,.abort,.select,.require,.bind,.invoke,.body,.recur,.withDepth]

def Pin.entry (b : Nat) : Pin → Nat × Term
  | .outcome => (b,lam (univ 0) (andT B ♯0))
  | .yield => (b+1,lam (univ 0) (lam ♯0 (mkPair B ♯2 Y ♯0)))
  | .abort => (b+2,lam (univ 0) (lam ♯0 (mkPair B ♯2 F ♯0)))
  | .select => (b+3,lam (univ 0) (lam B (lam (glob b ⋆ ♯1) (lam (glob b ⋆ ♯2)
      (glob 11 ⋆ (glob b ⋆ ♯3) ⋆ ♯2 ⋆ ♯1 ⋆ ♯0)))))
  | .require => (b+4,lam (univ 0) (lam ♯0 (lam B (lam (glob b ⋆ ♯2)
      (glob (b+3) ⋆ ♯3 ⋆ ♯1 ⋆ ♯0 ⋆ (glob (b+2) ⋆ ♯3 ⋆ ♯2))))))
  | .bind => (b+5,lam (univ 0) (lam ♯0 (lam (glob b ⋆ ♯1) (lam (♯2 ⇒' glob b ⋆ ♯3)
      (glob (b+4) ⋆ ♯3 ⋆ ♯2 ⋆ proj .first B ♯4 ♯1 ⋆ (♯0 ⋆ proj .second B ♯4 ♯1))))))
  | .invoke => (b+6,lam (univ 0) (lam (glob b ⋆ ♯0) (lam (♯1 ⇒' glob 91)
      (glob 99 ⋆ proj .first B ♯3 ♯1 ⋆ (♯0 ⋆ proj .second B ♯3 ♯1)))))
  | .body => (b+7,lam (univ 0) (N ⇒' (N ⇒' glob b ⋆ ♯2) ⇒' glob b ⋆ ♯2))
  | .recur => (b+8,lam (univ 0) (lam ♯0 (lam (glob (b+7) ⋆ ♯1) (lam N
      (inductionN (N ⇒' glob b ⋆ ♯5) (lam N (glob (b+2) ⋆ ♯4 ⋆ ♯3))
        (lam N (lam (N ⇒' glob b ⋆ ♯5) (lam N (♯4 ⋆ ♯0 ⋆ ♯1)))) ♯0)))))
  | .withDepth => (b+9,lam (univ 0) (lam ♯0 (lam (glob (b+7) ⋆ ♯1) (lam N
      (lam ((N ⇒' glob b ⋆ ♯4) ⇒' glob 91) (♯0 ⋆ (glob (b+8) ⋆ ♯4 ⋆ ♯3 ⋆ ♯2 ⋆ ♯1)))))))

def pinned (m : Module) (base : Nat) :=
  Pin.all.all fun s => decide (definitionAt m (s.entry base).1 = some (s.entry base).2)

def Pins (D : Defs) (base : Nat) :=
  ∀ s : Pin, Red D (glob (s.entry base).1) (s.entry base).2

theorem pins_of_checked (h : Derives [] m ps E) (p : pinned m base = true) :
    Pins (interpretation E) base := by
  intro s
  have all : ∀ k : Pin, k ∈ Pin.all := by intro k; cases k <;> decide
  exact checked_def h (of_decide_eq_true (List.all_eq_true.mp p s (all s)))

def resultTy (pair : Bool) := if pair then andT N N else N
def payload (pair : Bool) (x y : Term) := if pair then mkPair N N x y else x
def low (pair : Bool) (v : Term) := if pair then proj .first N N v else v
def high (pair : Bool) (v : Term) := if pair then proj .second N N v else Z
def fnTy (b : Nat) (pair : Bool) := N ⇒' glob b ⋆ resultTy pair
def liftArgs (ρ : Nat → Term) := fun i => shift 1 (ρ i)
def bound (pair : Bool) (v : Term) (ρ : Nat → Term) :=
  extend (low pair v) (high pair v) ρ

def select (b : Nat) (pair inner : Bool) (c yes no : Term) :=
  if inner then glob (b+3) ⋆ resultTy pair ⋆ c ⋆ yes ⋆ no else glob 98 ⋆ c ⋆ yes ⋆ no

def require (b : Nat) (pair inner : Bool) (c t : Term) :=
  if inner then glob (b+4) ⋆ resultTy pair ⋆ payload pair Z Z ⋆ c ⋆ t else glob 99 ⋆ c ⋆ t

def invoke (b : Nat) (pair inner : Bool) (t next : Term) :=
  if inner then glob (b+5) ⋆ resultTy pair ⋆ payload pair Z Z ⋆ t ⋆ next
  else glob (b+6) ⋆ resultTy pair ⋆ t ⋆ next

def Path.render (base : Nat) (pair inner : Bool) (enc : Encoding)
    (ρ : Nat → Term) (more : Term) : Path → Term
  | .yield a d =>
    let x := a.render enc ρ emptyBindings
    if inner then glob (base+1) ⋆ resultTy pair ⋆ payload pair x (d.render enc ρ emptyBindings)
    else glob 95 ⋆ x
  | .denied => if inner then glob (base+2) ⋆ resultTy pair ⋆ payload pair Z Z else glob 96
  | .fault => if inner then glob (base+2) ⋆ resultTy pair ⋆ payload pair Z Z else glob 97
  | .guard c t =>
    require base pair inner (c.code enc ρ) (t.render base pair inner enc ρ more)
  | .branch c t f =>
    select base pair inner (c.code enc ρ) (t.render base pair inner enc ρ more)
      (f.render base pair inner enc ρ more)
  | .call a next =>
    invoke base pair inner (more ⋆ a.render enc ρ emptyBindings)
      (lam (resultTy pair) (next.render base pair inner enc (bound pair ♯0 (liftArgs ρ)) (shift 1 more)))

def Body.stepTerm (b : Body) (base : Nat) (enc : Encoding) :=
  lam N (lam (fnTy base b.pair) (b.step.render base b.pair true enc (fun _ => ♯1) ♯0))

def Body.entryTerm (b : Body) (base : Nat) (enc : Encoding) (ρ : Nat → Term) :=
  lam (fnTy base b.pair) (b.entry.render base b.pair false enc (liftArgs ρ) ♯0)

def Body.withDepth (b : Body) (base : Nat) (enc : Encoding) (ρ : Nat → Term) (depth : Term) :=
  glob (base+9) ⋆ resultTy b.pair ⋆ payload b.pair Z Z ⋆ b.stepTerm base enc ⋆ depth ⋆
    b.entryTerm base enc ρ

def Body.family (b : Body) (base : Nat) (enc : Encoding) (ρ : Nat → Term) :=
  let t := b.withDepth base enc (liftArgs ρ) ♯0
  lam N (match b.pre with | some c => glob 99 ⋆ c.code enc (liftArgs ρ) ⋆ t | none => t)

theorem sub_type (pair : Bool) : sub σ (resultTy pair) = resultTy pair := by cases pair <;> rfl

theorem sub_payload (pair : Bool) :
    sub σ (payload pair x y) = payload pair (sub σ x) (sub σ y) := by cases pair <;> rfl

private theorem sub_bound (pair : Bool) (ρ : Nat → Term) :
    (fun i => sub σ (bound pair v ρ i)) =
      bound pair (sub σ v) (fun i => sub σ (ρ i)) := by
  funext i
  cases i with
  | zero => cases pair <;> rfl
  | succ i => cases i <;> cases pair <;> rfl

private theorem sub_lift (t : Term) : sub (up σ) (shift 1 t) = shift 1 (sub σ t) := by
  simp only [shift,sub_rename,rename_sub]
  rfl

private theorem sub_liftArgs (ρ : Nat → Term) :
    (fun i => sub (up σ) (liftArgs ρ i)) = liftArgs (fun i => sub σ (ρ i)) :=
  funext fun _ => sub_lift _

theorem Path.sub_render (t : Path) :
    sub σ (t.render base pair inner enc ρ more) =
      t.render base pair inner enc (fun i => sub σ (ρ i)) (sub σ more) := by
  induction t generalizing σ ρ more with
  | call a next ih =>
    cases inner <;> simp only [render,invoke,ite_true,Bool.false_eq_true,ite_false,sub,
      sub_type,sub_payload,Expr.sub_render,ih,sub_lift,sub_bound,sub_liftArgs,up] <;> rfl
  | _ =>
    cases inner <;> simp only [render,select,require,ite_true,Bool.false_eq_true,ite_false,sub,
      sub_type,sub_payload,Expr.sub_render,Test.sub_code, *] <;> rfl

theorem Body.sub_stepTerm (b : Body) :
    sub σ (b.stepTerm base enc) = b.stepTerm base enc := by
  simp only [stepTerm,fnTy,sub,sub_type,Path.sub_render,up,N]
  rfl

theorem Body.sub_entryTerm (b : Body) :
    sub σ (b.entryTerm base enc ρ) = b.entryTerm base enc (fun i => sub σ (ρ i)) := by
  simp only [entryTerm,fnTy,sub,sub_type,Path.sub_render,sub_liftArgs,up,N]

theorem Body.sub_withDepth (b : Body) :
    sub σ (b.withDepth base enc ρ k) = b.withDepth base enc (fun i => sub σ (ρ i)) (sub σ k) := by
  simp only [withDepth,sub,sub_type,sub_payload,sub_stepTerm,sub_entryTerm,Z]

theorem Body.sub_family (b : Body) :
    sub σ (b.family base enc ρ) = b.family base enc (fun i => sub σ (ρ i)) := by
  unfold family
  cases b.pre <;> simp only [sub,sub_withDepth,sub_liftArgs,Test.sub_code,up,N]

theorem apply_next (t : Path) (v : Term) :
    Conv D (lam (resultTy pair) (t.render base pair inner enc (bound pair ♯0 (liftArgs ρ))
      (shift 1 more)) ⋆ v) (t.render base pair inner enc (bound pair v ρ) more) := by
  have undo : (fun i => sub (pushMany [v]) (liftArgs ρ i)) = ρ := funext fun _ => inst_shift _ _
  refine (one .refl v).conv.trans ?_
  rw [Path.sub_render,sub_bound,undo]
  change Conv D (t.render _ _ _ _ (bound pair v ρ) (inst (shift 1 more) v)) _
  rw [inst_shift]

theorem Body.apply_entry (b : Body) (f : Term) :
    Conv D (b.entryTerm base enc ρ ⋆ f) (b.entry.render base b.pair false enc ρ f) := by
  have undo : (fun i => sub (pushMany [f]) (liftArgs ρ i)) = ρ := funext fun _ => inst_shift _ _
  refine (one .refl f).conv.trans ?_
  rw [Path.sub_render,undo]
  exact .refl _

theorem Body.apply_step (b : Body) (x f : Term) :
    Conv D (b.stepTerm base enc ⋆ x ⋆ f) (b.step.render base b.pair true enc (fun _ => x) f) := by
  refine (two .refl x f).conv.trans ?_
  rw [Path.sub_render]
  exact .refl _

theorem Body.apply_family (b : Body) (k : Term) :
    Conv D (b.family base enc ρ ⋆ k)
      (match b.pre with
       | some c => glob 99 ⋆ c.code enc ρ ⋆ b.withDepth base enc ρ k
       | none => b.withDepth base enc ρ k) := by
  have undo : (fun i => sub (pushMany [k]) (liftArgs ρ i)) = ρ := funext fun _ => inst_shift _ _
  refine (one .refl k).conv.trans ?_
  cases b.pre <;> simp only [sub,sub_withDepth,Test.sub_code,undo] <;> exact .refl _

end Oath.BIR.Calls
