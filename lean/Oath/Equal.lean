import Oath.Weak

namespace Oath
open Term

/-- A miss permits a different comparison strategy. Running out of fuel
    aborts the whole computation, including speculative comparisons. -/
inductive Found (P : Prop) where
  | yes : P → Found P
  | miss

def Found.map (f : P → Q) : Found P → Found Q
  | .yes p => .yes (f p)
  | .miss => .miss

abbrev Compare (R : Term → Term → Prop) := (a b : Term) → Run (Found (R a b))

private def atom {α : Type} [DecidableEq α] (c : α → Term)
    {R : Term → Term → Prop} (refl : ∀ t, R t t) (i j : α) : Run (Found (R (c i) (c j))) :=
  if h : i = j then pure (.yes (by rw [h]; exact refl _)) else pure .miss

private def children {R : Term → Term → Prop} (op : Term → Term → Term)
    (congr : ∀ ⦃a b x y⦄, R a b → R x y → R (op a x) (op b y)) (cmp : Compare R)
    (a x b y : Term) : Run (Found (R (op a x) (op b y))) := do
  match ← cmp a b with
  | .miss => return .miss
  | .yes p => return (← cmp x y).map (congr p)

/- Shared descent for syntax identity and conversion of weak heads.
   Never call an unbounded structural equality procedure on a shared DAG. -/
private def descend {R : Term → Term → Prop} (refl : ∀ t, R t t)
    (app : ∀ ⦃a b x y⦄, R a b → R x y → R (a ⋆ x) (b ⋆ y))
    (prod : ∀ ⦃a b x y⦄, R a b → R x y → R (pi a x) (pi b y))
    (abs : ∀ ⦃a b x y⦄, R a b → R x y → R (lam a x) (lam b y))
    (cmp : Compare R) : Compare R
  | .var i, .var j => atom var refl i j
  | .glob i, .glob j => atom glob refl i j
  | .univ i, .univ j => atom univ refl i j
  | .con c, .con d => atom con refl c d
  | .app a x, .app b y => children Term.app app cmp a x b y
  | .pi a x, .pi b y => children pi prod cmp a x b y
  | .lam a x, .lam b y => children lam abs cmp a x b y
  | _, _ => pure .miss

private theorem congr₂ (op : Term → Term → Term) ⦃a b x y : Term⦄
    (h : a = b) (p : x = y) : op a x = op b y := by rw [h,p]

def identical : Nat → Compare Eq
  | 0, _, _ => failure
  | d+1, a, b => tick *> descend (R := Eq) Eq.refl (congr₂ Term.app)
      (congr₂ pi) (congr₂ lam) (identical d) a b

private def common {D : Defs} (cmp : Compare (Conv D)) : Compare (Conv D)
  | f ⋆ a, g ⋆ b => do
    match ← identical maxDepth f g with
    | .miss => return .miss
    | .yes e => return (← cmp a b).map (Conv.app (by rw [e]))
  | _, _ => pure .miss

def equal (E : Env) (v : Valid E) : Nat → Compare (Conv (defs E))
  | 0, _, _ => failure
  | d+1, a, b => do
    tick
    if let .yes e ← identical maxDepth a b then return .yes (by rw [e])
    if let .yes e ← common (equal E v d) a b then return .yes e
    let x ← weak E v maxDepth a
    let y ← weak E v maxDepth b
    let result ← descend (R := Conv (defs E)) Conv.refl (fun _ _ _ _ => Conv.app)
      (fun _ _ _ _ => Conv.pi) (fun _ _ _ _ => Conv.lam) (equal E v d) x.val y.val
    return result.map fun e => x.property.conv.trans (e.trans y.property.conv.symm)

end Oath
