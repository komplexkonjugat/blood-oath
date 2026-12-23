/- The order of these tags is part of OCS1. The judgment operates on
   trees; the input tables also have a separate, checked sharing layer. -/
import Std

namespace Oath

inductive Prim where
  | nat | zero | succ | natElim
  | vector | nil | cons | vecElim
  | id | refl | idElim
  | sigma | pair | first | second
  | bool | yes | no | boolElim | boolElim1
  | list | empty | link | listElim | listElim1
  deriving Repr, DecidableEq, Inhabited

inductive Term where
  | var (index : Nat)
  | univ (level : Nat)
  | con (op : Prim)
  | glob (slot : Nat)
  | app (fn arg : Term)
  | pi (domain body : Term)
  | lam (domain body : Term)
  deriving Repr, DecidableEq, Inhabited

infixl:80 " ⋆ " => Term.app
infixr:57 " ⇒' " => Term.pi
prefix:max "♯" => Term.var

namespace Term

def upR (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Nat → Nat) : Term → Term
  | var i => var (ρ i)
  | univ i => univ i
  | con c => con c
  | glob i => glob i
  | app a b => rename ρ a ⋆ rename ρ b
  | pi a b => pi (rename ρ a) (rename (upR ρ) b)
  | lam a b => lam (rename ρ a) (rename (upR ρ) b)

def shift (n : Nat) := rename (· + n)

def up (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i+1 => shift 1 (σ i)

def sub (σ : Nat → Term) : Term → Term
  | var i => σ i
  | univ i => univ i
  | con c => con c
  | glob i => glob i
  | app a b => sub σ a ⋆ sub σ b
  | pi a b => pi (sub σ a) (sub (up σ) b)
  | lam a b => lam (sub σ a) (sub (up σ) b)

def push (u : Term) (σ : Nat → Term) : Nat → Term
  | 0 => u
  | i+1 => σ i

def inst (b u : Term) := sub (push u var) b

theorem rename_comp (ρ τ : Nat → Nat) (t : Term) :
    rename ρ (rename τ t) = rename (ρ ∘ τ) t := by
  have upc (r s : Nat → Nat) : upR r ∘ upR s = upR (r ∘ s) := by
    funext i; cases i <;> rfl
  induction t generalizing ρ τ <;> simp [rename, *]

theorem sub_rename (σ : Nat → Term) (ρ : Nat → Nat) (t : Term) :
    sub σ (rename ρ t) = sub (σ ∘ ρ) t := by
  have upc (s : Nat → Term) (r : Nat → Nat) : up s ∘ upR r = up (s ∘ r) := by
    funext i; cases i <;> rfl
  induction t generalizing σ ρ <;> simp [sub, rename, *]

theorem rename_sub (ρ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    rename ρ (sub σ t) = sub (rename ρ ∘ σ) t := by
  have upc (r : Nat → Nat) (s : Nat → Term) :
      rename (upR r) ∘ up s = up (rename r ∘ s) := by
    funext i; cases i with
    | zero => rfl
    | succ i =>
      change rename (upR r) (shift 1 (s i)) = shift 1 (rename r (s i))
      simp only [shift, rename_comp]
      rfl
  induction t generalizing ρ σ <;> simp [sub, rename, *]

theorem sub_comp (σ τ : Nat → Term) (t : Term) :
    sub σ (sub τ t) = sub (sub σ ∘ τ) t := by
  have upc (s r : Nat → Term) : sub (up s) ∘ up r = up (sub s ∘ r) := by
    funext i; cases i with
    | zero => rfl
    | succ i =>
      change sub (up s) (shift 1 (r i)) = shift 1 (sub s (r i))
      simp only [shift, sub_rename, rename_sub]
      rfl
  induction t generalizing σ τ <;> simp [sub, *]

@[simp] theorem sub_var (t : Term) : sub var t = t := by
  have h : up var = var := by funext i; cases i <;> rfl
  induction t <;> simp [sub, *]

theorem rename_as_sub (ρ : Nat → Nat) (t : Term) : rename ρ t = sub (var ∘ ρ) t := by
  rw [← sub_rename, sub_var]

@[simp] theorem inst_shift (t x : Term) : inst (shift 1 t) x = t := by
  unfold inst shift
  rw [sub_rename]
  exact sub_var t

@[simp] theorem inst_up (t x : Term) (σ : Nat → Term) :
    inst (sub (up σ) t) x = sub (push x σ) t := by
  unfold inst
  rw [sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_shift (σ i) x

theorem sub_inst (σ : Nat → Term) (b x : Term) :
    sub σ (inst b x) = inst (sub (up σ) b) (sub σ x) := by
  rw [inst_up]
  unfold inst
  rw [sub_comp]
  congr 1
  funext i; cases i <;> rfl

theorem rename_inst (ρ : Nat → Nat) (b x : Term) :
    rename ρ (inst b x) = inst (rename (upR ρ) b) (rename ρ x) := by
  have h : up (var ∘ ρ) = var ∘ upR ρ := by funext i; cases i <;> rfl
  simp only [rename_as_sub, sub_inst, h]

def inScope (n g : Nat) : Term → Bool
  | var i => i < n
  | univ _ | con _ => true
  | glob i => i < g
  | app a b => inScope n g a && inScope n g b
  | pi a b | lam a b => inScope n g a && inScope (n+1) g b

theorem sub_scoped {t : Term} {n g : Nat} (h : inScope n g t = true)
    {σ : Nat → Term} (fix : ∀ i, i < n → σ i = var i) : sub σ t = t := by
  have keep {r : Nat → Term} {k} (p : ∀ i, i < k → r i = var i) :
      ∀ i, i < k + 1 → up r i = var i := by
    intro i hi; cases i with
    | zero => rfl
    | succ i => rw [up, p i (Nat.lt_of_succ_lt_succ hi)]; rfl
  induction t generalizing n σ <;> simp [inScope] at h <;> simp only [sub]
  case var i => exact fix i h
  all_goals first | rfl | (congr 1 <;> solve_by_elim [keep, h.1, h.2])

def Closed (t : Term) := ∀ σ, sub σ t = t

theorem closed {t : Term} {g} (h : inScope 0 g t = true) : Closed t :=
  fun _ => sub_scoped h (fun _ p => False.elim (Nat.not_lt_zero _ p))

theorem Closed.rename {t : Term} (h : Closed t) (ρ : Nat → Nat) : t.rename ρ = t := by
  rw [rename_as_sub, h]

end Term

open Term

/-- Fixed signatures, in fully explicit binder order. -/
def signature : Prim → Term
  | .nat | .bool => univ 0
  | .zero => con .nat
  | .succ => con .nat ⇒' con .nat
  | .natElim =>
    (con .nat ⇒' univ 0) ⇒' (♯0 ⋆ con .zero) ⇒'
    (con .nat ⇒' (♯2 ⋆ ♯0) ⇒' ♯3 ⋆ (con .succ ⋆ ♯1)) ⇒' con .nat ⇒' ♯3 ⋆ ♯0
  | .vector => univ 0 ⇒' con .nat ⇒' univ 0
  | .nil => univ 0 ⇒' con .vector ⋆ ♯0 ⋆ con .zero
  | .cons => univ 0 ⇒' con .nat ⇒' ♯1 ⇒' (con .vector ⋆ ♯2 ⋆ ♯1) ⇒'
      con .vector ⋆ ♯3 ⋆ (con .succ ⋆ ♯2)
  | .vecElim => univ 0 ⇒' (con .nat ⇒' (con .vector ⋆ ♯1 ⋆ ♯0) ⇒' univ 0) ⇒'
      (♯0 ⋆ con .zero ⋆ (con .nil ⋆ ♯1)) ⇒'
      (con .nat ⇒' ♯3 ⇒' (con .vector ⋆ ♯4 ⋆ ♯1) ⇒' (♯4 ⋆ ♯2 ⋆ ♯0) ⇒'
       ♯5 ⋆ (con .succ ⋆ ♯3) ⋆ (con .cons ⋆ ♯6 ⋆ ♯3 ⋆ ♯2 ⋆ ♯1)) ⇒'
      con .nat ⇒' (con .vector ⋆ ♯4 ⋆ ♯0) ⇒' ♯4 ⋆ ♯1 ⋆ ♯0
  | .id => univ 0 ⇒' ♯0 ⇒' ♯1 ⇒' univ 0
  | .refl => univ 0 ⇒' ♯0 ⇒' con .id ⋆ ♯1 ⋆ ♯0 ⋆ ♯0
  | .idElim => univ 0 ⇒' ♯0 ⇒' (♯1 ⇒' (con .id ⋆ ♯2 ⋆ ♯1 ⋆ ♯0) ⇒' univ 0) ⇒'
      (♯0 ⋆ ♯1 ⋆ (con .refl ⋆ ♯2 ⋆ ♯1)) ⇒' ♯3 ⇒'
      (con .id ⋆ ♯4 ⋆ ♯3 ⋆ ♯0) ⇒' ♯3 ⋆ ♯1 ⋆ ♯0
  | .sigma => univ 0 ⇒' (♯0 ⇒' univ 0) ⇒' univ 0
  | .pair => univ 0 ⇒' (♯0 ⇒' univ 0) ⇒' ♯1 ⇒' (♯1 ⋆ ♯0) ⇒' con .sigma ⋆ ♯3 ⋆ ♯2
  | .first => univ 0 ⇒' (♯0 ⇒' univ 0) ⇒' (con .sigma ⋆ ♯1 ⋆ ♯0) ⇒' ♯2
  | .second => univ 0 ⇒' (♯0 ⇒' univ 0) ⇒' (con .sigma ⋆ ♯1 ⋆ ♯0) ⇒'
      ♯1 ⋆ (con .first ⋆ ♯2 ⋆ ♯1 ⋆ ♯0)
  | .yes | .no => con .bool
  | .boolElim => (con .bool ⇒' univ 0) ⇒' (♯0 ⋆ con .yes) ⇒' (♯1 ⋆ con .no) ⇒'
      con .bool ⇒' ♯3 ⋆ ♯0
  | .boolElim1 => (con .bool ⇒' univ 1) ⇒' (♯0 ⋆ con .yes) ⇒' (♯1 ⋆ con .no) ⇒'
      con .bool ⇒' ♯3 ⋆ ♯0
  | .list => univ 0 ⇒' univ 0
  | .empty => univ 0 ⇒' con .list ⋆ ♯0
  | .link => univ 0 ⇒' ♯0 ⇒' (con .list ⋆ ♯1) ⇒' con .list ⋆ ♯2
  | .listElim => univ 0 ⇒' ((con .list ⋆ ♯0) ⇒' univ 0) ⇒'
      (♯0 ⋆ (con .empty ⋆ ♯1)) ⇒'
      (♯2 ⇒' (con .list ⋆ ♯3) ⇒' (♯3 ⋆ ♯0) ⇒' ♯4 ⋆ (con .link ⋆ ♯5 ⋆ ♯2 ⋆ ♯1)) ⇒'
      (con .list ⋆ ♯3) ⇒' ♯3 ⋆ ♯0
  | .listElim1 => univ 0 ⇒' ((con .list ⋆ ♯0) ⇒' univ 1) ⇒'
      (♯0 ⋆ (con .empty ⋆ ♯1)) ⇒'
      (♯2 ⇒' (con .list ⋆ ♯3) ⇒' (♯3 ⋆ ♯0) ⇒' ♯4 ⋆ (con .link ⋆ ♯5 ⋆ ♯2 ⋆ ♯1)) ⇒'
      (con .list ⋆ ♯3) ⇒' ♯3 ⋆ ♯0

theorem signature_closed (c : Prim) : Closed (signature c) := by
  apply closed (g := 0)
  cases c <;> decide

end Oath
