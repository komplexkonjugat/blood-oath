import Oath.Equal

/- Each successful synthesis includes the corresponding derivation in
   the declarative calculus. Neither a conversion cache nor an externally
   asserted global environment is an input to module checking. -/
namespace Oath
open Term

def sort (E : Env) (v : Valid E) {Γ : Ctx} {t : Term} (ty : {A // Ty E Γ t A}) :
    Checked (fun i => Ty E Γ t (univ i)) := do
  let w ← weak E v maxDepth ty.val
  match h : w.val with
  | .univ i => return ⟨i, ty.property.conv (h ▸ w.property.conv)⟩
  | _ => failure

theorem Ty.appMany {xs : List Term}
    (h : Ty E Γ f (Term.sub (pushMany xs) (A ⇒' B))) (a : Ty E Γ x (Term.sub (pushMany xs) A)) :
    Ty E Γ (f ⋆ x) (Term.sub (pushMany (x :: xs)) B) := by
  rw [Term.sub] at h
  rw [pushMany, ← inst_up]
  exact h.app a

/-- Substitution preserves a syntactic Pi head. In every other case
    discharge the pending arguments before trying weak-head reduction. -/
def function (E : Env) (v : Valid E) {Γ : Ctx} {t : Term}
    (b : Batch (Ty E Γ t)) : Run (Batch (Ty E Γ t)) := do
  if let .pi .. := b.term then
    tick
    return b
  let a ← b.finish
  let w ← weak E v maxDepth a.val
  return .ready w.val (a.property.conv w.property.conv)

-- Name the continuations so a replay can split a large synthesis at
-- child boundaries. The checker always supplies the recursive calls.
def abstractBody (E : Env) (v : Valid E) {Γ : Ctx} {A t : Term}
    (typeOf : Run (Batch (Ty E Γ A))) (body : Run (Batch (Ty E (A::Γ) t))) :
    Run (Batch (Ty E Γ (lam A t))) := do
  tick
  let a ← sort E v (← (← typeOf).finish)
  let b ← (← body).finish
  return .ready (pi A b.val) (.lam a.property b.property)

def applyBody (E : Env) (v : Valid E) {Γ : Ctx} {f x : Term}
    (callee : Run (Batch (Ty E Γ f))) (operand : Run (Batch (Ty E Γ x))) :
    Run (Batch (Ty E Γ (f ⋆ x))) := do
  tick
  let w ← function E v (← callee)
  match h : w.term with
  | .pi A B =>
    let dom ← substituteMany A w.args
    let arg ← (← operand).finish
    match ← equal E v maxDepth arg.val dom.val with
    | .miss => failure
    | .yes e =>
      have p : Ty E Γ f (sub (pushMany w.args) (pi A B)) := h ▸ w.valid
      have a : Ty E Γ x (sub (pushMany w.args) A) := dom.property ▸ arg.property.conv e
      return ⟨B, x :: w.args, p.appMany a⟩
  | _ => failure

def synth (E : Env) (v : Valid E) : Nat → (Γ : Ctx) → (t : Term) → Run (Batch (Ty E Γ t))
  | 0, _, _ => failure
  | _+1, _, .univ i => tick *> pure (.ready (univ (i+1)) .univ)
  | _+1, _, .con c => tick *> pure (.ready (signature c) .con)
  | _+1, _, .glob i => do
    tick
    match e : E[i]? with
    | none => failure
    | some b => return .ready b.ty (.glob e (v.closed e).1)
  | _+1, Γ, .var i => do
    tick
    match e : Γ[i]? with
    | none => failure
    | some A =>
      let a ← liftTerm (i+1) A
      return .ready a.val (a.property.symm ▸ Ty.var (Lookup.get e))
  | d+1, Γ, .pi A B => do
    tick
    let a ← sort E v (← (← synth E v d Γ A).finish)
    let b ← sort E v (← (← synth E v d (A :: Γ) B).finish)
    return .ready (univ (max a.val b.val)) (.pi a.property b.property)
  | d+1, Γ, .lam A t => abstractBody E v (synth E v d Γ A) (synth E v d (A :: Γ) t)
  | d+1, Γ, .app f x => applyBody E v (synth E v d Γ f) (synth E v d Γ x)

def infer (E : Env) (v : Valid E) (d : Nat) (Γ : Ctx) (t : Term) : Checked (Ty E Γ t) := do
  (← synth E v d Γ t).finish

def declareWith (E : Env) (v : Valid E) (A t : Term) (body : Run (Batch (Ty E [] t))) :
    Run (PLift (Checks E t A)) := do
  let level ← sort E v (← infer E v maxDepth [] A)
  let actual ← (← body).finish
  match ← equal E v maxDepth actual.val A with
  | .miss => failure
  | .yes h => return ⟨⟨⟨level.val, level.property⟩, actual.property.conv h⟩⟩

def declare (E : Env) (v : Valid E) (A t : Term) :=
  declareWith E v A t (synth E v maxDepth [] t)

end Oath
