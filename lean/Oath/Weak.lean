import Oath.Rewrite

namespace Oath
open Term

/- Only an eliminator at the right arity can demand its argument.
   The proof in each successful result rules out a wrong field, index,
   argument order or recursive motive level. -/
def eliminates : Term → Bool
  | con .natElim ⋆ _ ⋆ _ ⋆ _
  | con .vecElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _
  | con .idElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _
  | con .first ⋆ _ ⋆ _ | con .second ⋆ _ ⋆ _
  | con .boolElim ⋆ _ ⋆ _ ⋆ _ | con .boolElim1 ⋆ _ ⋆ _ ⋆ _
  | con .listElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ | con .listElim1 ⋆ _ ⋆ _ ⋆ _ ⋆ _ => true
  | _ => false

def reduce : (f a : Term) → Option {r // Root f a r}
  | con .natElim ⋆ _ ⋆ z ⋆ _, con .zero => some ⟨z,.nz⟩
  | con .natElim ⋆ P ⋆ z ⋆ s, con .succ ⋆ n =>
    some ⟨s ⋆ n ⋆ (con .natElim ⋆ P ⋆ z ⋆ s ⋆ n), .ns⟩
  | con .vecElim ⋆ _ ⋆ _ ⋆ z ⋆ _ ⋆ _, con .nil ⋆ _ => some ⟨z,.vz⟩
  | con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ _, con .cons ⋆ _ ⋆ n ⋆ x ⋆ xs =>
    some ⟨s ⋆ n ⋆ x ⋆ xs ⋆ (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ n ⋆ xs), .vs⟩
  | con .idElim ⋆ _ ⋆ _ ⋆ _ ⋆ d ⋆ _, con .refl ⋆ _ ⋆ _ => some ⟨d,.j⟩
  | con .first ⋆ _ ⋆ _, con .pair ⋆ _ ⋆ _ ⋆ x ⋆ _ => some ⟨x,.fst⟩
  | con .second ⋆ _ ⋆ _, con .pair ⋆ _ ⋆ _ ⋆ _ ⋆ y => some ⟨y,.snd⟩
  | con .boolElim ⋆ _ ⋆ t ⋆ _, con .yes => some ⟨t,.bt⟩
  | con .boolElim ⋆ _ ⋆ _ ⋆ f, con .no => some ⟨f,.bf⟩
  | con .boolElim1 ⋆ _ ⋆ t ⋆ _, con .yes => some ⟨t,.bt1⟩
  | con .boolElim1 ⋆ _ ⋆ _ ⋆ f, con .no => some ⟨f,.bf1⟩
  | con .listElim ⋆ _ ⋆ _ ⋆ z ⋆ _, con .empty ⋆ _ => some ⟨z,.lz⟩
  | con .listElim ⋆ A ⋆ P ⋆ z ⋆ s, con .link ⋆ _ ⋆ x ⋆ xs =>
    some ⟨s ⋆ x ⋆ xs ⋆ (con .listElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs), .ls⟩
  | con .listElim1 ⋆ _ ⋆ _ ⋆ z ⋆ _, con .empty ⋆ _ => some ⟨z,.lz1⟩
  | con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s, con .link ⋆ _ ⋆ x ⋆ xs =>
    some ⟨s ⋆ x ⋆ xs ⋆ (con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs), .ls1⟩
  | _, _ => none

theorem Red.app (h : Red D f g) (p : Red D a b) : Red D (f ⋆ a) (g ⋆ b) :=
  (h.map (f := (· ⋆ a)) (fun s => Par.app s (.refl _))).trans
    (p.map (f := (g ⋆ ·)) (fun s => Par.app (.refl _) s))

theorem Red.conv (h : Red D a b) : Conv D a b := ⟨_,h,.refl⟩

theorem Red.betaMany {xs : List Term}
    (h : Red D f (sub (pushMany xs) (lam A b))) (x : Term) :
    Red D (f ⋆ x) (sub (pushMany (x :: xs)) b) := by
  rw [sub] at h
  rw [pushMany, ← inst_up]
  exact (h.app .refl).step (.root .beta)

/- Only an exposed lambda can cross a callee boundary with arguments
   pending. A scrutinee is always forced in a separate run of the traversal
   sharing the same fuel. -/
private def weakSpine (E : Env) (v : Valid E) : Nat → (t : Term) → Run (Batch (Red (defs E) t))
  | 0, _ => failure
  | d+1, .glob i => do
    tick
    match e : E[i]? with
    | none => failure
    | some b =>
      if h : b.transparent then
        let u ← weakSpine E v d b.body
        have p : defs E i = some b.body := by simp [defs, e, h]
        return ⟨u.term, u.args, (Red.step .refl (.delta p (v.closed e).2)).trans u.valid⟩
      else return .ready (glob i) .refl
  | d+1, .app f x => do
    tick
    let g ← weakSpine E v d f
    match h : g.term with
    | .lam A b =>
      have r : Red (defs E) f (sub (pushMany g.args) (lam A b)) := h ▸ g.valid
      have s := r.betaMany x
      if let .lam .. := b then
        -- Charge the next head just as in the recursive call below.
        guard (d != 0)
        tick
        return ⟨b, x :: g.args, s⟩
      let u ← substituteMany b (x :: g.args)
      let w ← weakSpine E v d u.val
      have p : Red (defs E) (f ⋆ x) u.val := u.property.symm ▸ s
      return ⟨w.term, w.args, p.trans w.valid⟩
    | _ =>
      let a ← g.finish
      if eliminates a.val then
        let y ← (← weakSpine E v d x).finish
        if let some r := reduce a.val y.val then
          let w ← weakSpine E v d r.val
          return ⟨w.term, w.args, ((a.property.app y.property).step (.root r.property)).trans w.valid⟩
      return .ready (a.val ⋆ x) (a.property.app .refl)
  | _+1, t => tick *> pure (.ready t .refl)

def weak (E : Env) (v : Valid E) (d : Nat) (t : Term) : Checked (Red (defs E) t) := do
  (← weakSpine E v d t).finish

end Oath
