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
  | replace (arg : Term)

def action (e : Edit) (cut i : Nat) : Term :=
  if i < cut then var i else
    match e with
    | .lift n => var (i+n)
    | .replace t => if i = cut then shift cut t else var (i-1)

theorem action_lift (t : Term) (n : Nat) : sub (action (.lift n) 0) t = shift n t := by
  rw [shift, rename_as_sub]
  congr 1

theorem shift_zero (t : Term) : shift 0 t = t := by
  rw [shift, rename_as_sub]
  exact sub_var t

theorem action_replace (t x : Term) : sub (action (.replace x) 0) t = inst t x := by
  unfold inst
  congr 1
  funext i
  cases i <;> simp [action, push, shift_zero]

theorem action_up (e : Edit) (cut : Nat) : action e (cut+1) = up (action e cut) := by
  funext i
  cases i with
  | zero => simp [action, up]
  | succ i =>
    by_cases h : i < cut
    · simp [action, up, h]; rfl
    cases e with
    | lift n => simp [action, up, h, shift, rename, Nat.succ_add]
    | replace x =>
      by_cases p : i = cut
      · subst i
        simp only [action, Nat.lt_irrefl, ↓reduceIte, up, shift, rename_comp]
        congr 1
        funext
      · have f : i - 1 + 1 = i := by omega
        simp [action, up, h, p, shift, rename, f]

def rewrite : Nat → (e : Edit) → (cut : Nat) → (t : Term) →
    Checked (fun u => u = sub (action e cut) t)
  | 0, _, _, _ => failure
  | _+1, _, _, .con c => tick *> pure ⟨con c, rfl⟩
  | _+1, _, _, .glob i => tick *> pure ⟨glob i, rfl⟩
  | _+1, _, _, .univ i => tick *> pure ⟨univ i, rfl⟩
  | _+1, .lift n, cut, .var i =>
    tick *> pure ⟨action (.lift n) cut i, rfl⟩
  | d+1, .replace x, cut, .var i => do
    tick
    if h : i < cut then return ⟨var i, by simp [sub, action, h]⟩
    else if p : i = cut then
      if k : cut = 0 then return ⟨x, by simp [sub, action, p, k, shift_zero]⟩
      let u ← rewrite d (.lift cut) 0 x
      return ⟨u.val, by simp [sub, action, p, u.property, action_lift]⟩
    else return ⟨var (i-1), by simp [sub, action, h, p]⟩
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

def substitute (t x : Term) : Checked (fun u => u = inst t x) := do
  let r ← rewrite maxDepth (.replace x) 0 t
  return ⟨r.val, r.property.trans (action_replace _ _)⟩

end Oath
