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

def infer (E : Env) (v : Valid E) : Nat → (Γ : Ctx) → (t : Term) → Checked (Ty E Γ t)
  | 0, _, _ => failure
  | _+1, _, .univ i => tick *> pure ⟨univ (i+1),.univ⟩
  | _+1, _, .con c => tick *> pure ⟨signature c,.con⟩
  | _+1, _, .glob i => do
    tick
    match e : E[i]? with
    | none => failure
    | some b => return ⟨b.ty, .glob e (v.closed e).1⟩
  | _+1, Γ, .var i => do
    tick
    match e : Γ[i]? with
    | none => failure
    | some A =>
      let a ← liftTerm (i+1) A
      return ⟨a.val, a.property.symm ▸ Ty.var (Lookup.get e)⟩
  | d+1, Γ, .pi A B => do
    tick
    let a ← sort E v (← infer E v d Γ A)
    let b ← sort E v (← infer E v d (A :: Γ) B)
    return ⟨univ (max a.val b.val), .pi a.property b.property⟩
  | d+1, Γ, .lam A t => do
    tick
    let a ← sort E v (← infer E v d Γ A)
    let b ← infer E v d (A :: Γ) t
    return ⟨pi A b.val, .lam a.property b.property⟩
  | d+1, Γ, .app f x => do
    tick
    let callee ← infer E v d Γ f
    let w ← weak E v maxDepth callee.val
    match h : w.val with
    | .pi A B =>
      let arg ← infer E v d Γ x
      match ← equal E v maxDepth arg.val A with
      | .miss => failure
      | .yes e =>
        let t ← substitute B x
        have p : Ty E Γ f (pi A B) := callee.property.conv (h ▸ w.property.conv)
        return ⟨t.val, t.property.symm ▸ p.app (arg.property.conv e)⟩
    | _ => failure

def declare (E : Env) (v : Valid E) (A t : Term) : Run (PLift (Checks E t A)) := do
  let level ← sort E v (← infer E v maxDepth [] A)
  let actual ← infer E v maxDepth [] t
  match ← equal E v maxDepth actual.val A with
  | .miss => failure
  | .yes h => return ⟨⟨⟨level.val, level.property⟩, actual.property.conv h⟩⟩

end Oath
