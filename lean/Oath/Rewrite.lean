import Oath.Typing

/- The checker uses a shared counter and a separate stack bound. A
   successful return includes an erased derivation. No recursion on a
   substituted (potentially much larger) term is left unmetered. -/
namespace Oath
open Term

abbrev Run := StateT Nat Option
abbrev Checked {α : Type} (P : α → Prop) := Run {x // P x}

def tick : Run Unit
  | 0 => none
  | n+1 => some ((),n)

def maxDepth := 128

inductive Edit where
  | lift (amount : Nat)
  | replace (args : List Term)

/-- Newest argument first, just like the binders it replaces. The
    specification is used only in proofs, never to traverse an input. -/
def pushMany : List Term → Nat → Term
  | [] => var
  | x :: xs => push x (pushMany xs)

/-- Look up a replacement or return the index past the removed binders.
    The list contains at most one element per enclosing application. -/
def pick : List Term → Nat → Nat ⊕ Term
  | [], i => .inl i
  | x :: _, 0 => .inr x
  | _ :: xs, i+1 => pick xs i

def action (e : Edit) (cut i : Nat) : Term :=
  if i < cut then var i else
    match e with
    | .lift n => var (i+n)
    | .replace xs =>
      match pick xs (i-cut) with
      | .inl j => var (j+cut)
      | .inr x => shift cut x

theorem action_lift (t : Term) (n : Nat) : sub (action (.lift n) 0) t = shift n t := by
  rw [shift, rename_as_sub]
  congr 1

theorem shift_zero (t : Term) : shift 0 t = t := by
  rw [shift, rename_as_sub]
  exact sub_var t

theorem action_replace (xs : List Term) : action (.replace xs) 0 = pushMany xs := by
  funext i
  induction xs generalizing i with
  | nil => simp [action, pushMany, pick]
  | cons x xs ih =>
    cases i with
    | zero => simp [action, pushMany, pick, push, shift_zero]
    | succ i => simpa [action, pushMany, pick, push] using ih i

theorem action_up (e : Edit) (cut : Nat) : action e (cut+1) = up (action e cut) := by
  funext i
  cases i with
  | zero => simp [action, up]
  | succ i =>
    by_cases h : i < cut
    · simp [action, up, h]; rfl
    cases e with
    | lift n => simp [action, up, h, shift, rename, Nat.succ_add]
    | replace xs =>
      cases p : pick xs (i-cut) with
      | inl j => simp [action, up, h, p, shift, rename, Nat.add_assoc]
      | inr x =>
        simp [action, up, h, p, shift, rename_comp]
        congr 1
        funext

def rewrite : Nat → (e : Edit) → (cut : Nat) → (t : Term) →
    Checked (fun u => u = sub (action e cut) t)
  | 0, _, _, _ => failure
  | _+1, _, _, .con c => tick *> pure ⟨con c, rfl⟩
  | _+1, _, _, .glob i => tick *> pure ⟨glob i, rfl⟩
  | _+1, _, _, .univ i => tick *> pure ⟨univ i, rfl⟩
  | _+1, .lift n, cut, .var i =>
    tick *> pure ⟨action (.lift n) cut i, rfl⟩
  | d+1, .replace xs, cut, .var i => do
    tick
    if h : i < cut then return ⟨var i, by simp [sub, action, h]⟩
    else match p : pick xs (i-cut) with
    | .inl j => return ⟨var (j+cut), by simp [sub, action, h, p]⟩
    | .inr x =>
      if k : cut = 0 then return ⟨x, by simp [sub, action, h, p]; rw [k, shift_zero]⟩
      let u ← rewrite d (.lift cut) 0 x
      return ⟨u.val, by simp [sub, action, h, p, u.property, action_lift]⟩
  | d+1, e, cut, .app f x => do
    tick
    let a ← rewrite d e cut f
    let b ← rewrite d e cut x
    return ⟨a.val ⋆ b.val, by rw [sub, a.property, b.property]⟩
  | d+1, e, cut, .pi A B => do
    tick
    let a ← rewrite d e cut A
    let b ← rewrite d e (cut+1) B
    return ⟨pi a.val b.val, by rw [sub, a.property, b.property, action_up]⟩
  | d+1, e, cut, .lam A b => do
    tick
    let a ← rewrite d e cut A
    let t' ← rewrite d e (cut+1) b
    return ⟨lam a.val t'.val, by rw [sub, a.property, t'.property, action_up]⟩

def liftTerm (n : Nat) (t : Term) : Checked (fun u => u = shift n t) := do
  let r ← rewrite maxDepth (.lift n) 0 t
  return ⟨r.val, r.property.trans (action_lift _ _)⟩

def substituteMany (t : Term) : (xs : List Term) → Checked (fun u => u = sub (pushMany xs) t)
  | [] => pure ⟨t, by simp [pushMany]⟩
  | x :: xs => do
    let r ← rewrite maxDepth (.replace (x :: xs)) 0 t
    return ⟨r.val, by rw [r.property, action_replace]⟩

/-- The pending arguments belong to the caller's context. `valid`
    describes the result of performing the substitution, even before
    the metered traversal actually builds that result. -/
structure Batch (P : Term → Prop) where
  term : Term
  args : List Term
  valid : P (sub (pushMany args) term)

def Batch.ready {P : Term → Prop} (t : Term) (h : P t) : Batch P :=
  ⟨t, [], by simpa [pushMany]⟩

def Batch.finish {P : Term → Prop} (b : Batch P) : Checked P := do
  let u ← substituteMany b.term b.args
  return ⟨u.val, u.property.symm ▸ b.valid⟩

end Oath
