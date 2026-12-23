import Oath.Conversion

/- Declarative typing, independent of any algorithm or resource limit.
   The type on the right of `Ty` is taken modulo conversion. At a public
   judgment boundary we also require formation of the specified type.
   Contexts are local domains, innermost first. Global slots run in the
   opposite direction and are absolute. -/
namespace Oath
open Term

structure Binding where
  ty : Term
  body : Term
  transparent : Bool

abbrev Env := List Binding
abbrev Ctx := List Term

def defs (E : Env) : Defs := fun i =>
  E[i]?.bind fun b => if b.transparent then some b.body else none

inductive Lookup : Ctx → Nat → Term → Prop where
  | here : Lookup (A :: Γ) 0 (shift 1 A)
  | there : Lookup Γ i A → Lookup (B :: Γ) (i+1) (shift 1 A)

theorem Lookup.get (h : Γ[i]? = some A) : Lookup Γ i (shift (i+1) A) := by
  induction Γ generalizing i with
  | nil => simp at h
  | cons B Γ ih =>
    cases i with
    | zero => simp at h; subst B; exact .here
    | succ i =>
      have e : shift (i+1+1) A = shift 1 (shift (i+1) A) := by
        unfold shift
        rw [rename_comp]
        congr 1
        funext
      rw [e]
      exact .there (ih h)

inductive Ty (E : Env) : Ctx → Term → Term → Prop where
  | var : Lookup Γ i A → Ty E Γ (var i) A
  | con : Ty E Γ (con c) (signature c)
  | glob : E[i]? = some b → Closed b.ty → Ty E Γ (glob i) b.ty
  | univ : Ty E Γ (univ i) (univ (i+1))
  | pi : Ty E Γ A (univ i) → Ty E (A :: Γ) B (univ j) →
      Ty E Γ (pi A B) (univ (max i j))
  | lam : Ty E Γ A (univ i) → Ty E (A :: Γ) t B →
      Ty E Γ (lam A t) (pi A B)
  | app : Ty E Γ f (pi A B) → Ty E Γ x A → Ty E Γ (f ⋆ x) (inst B x)
  | conv : Ty E Γ t A → Conv (defs E) A B → Ty E Γ t B

def Checks (E : Env) (t A : Term) := (∃ i, Ty E [] A (univ i)) ∧ Ty E [] t A

/-- Both kinds of extension require an inhabitant. `body` records the
    derivation witness even for a theorem; `defs` never exposes that witness
    for conversion. -/
inductive Valid : Env → Prop where
  | start : Valid []
  | extend : Valid E → Checks E b.body b.ty → Valid (E ++ [b])

variable {Γ Δ : Ctx} {E : Env}

theorem Lookup.bound (h : Lookup Γ i A) : i < Γ.length := by
  induction h <;> simp [*]

theorem Ty.scope (h : Ty E Γ t A) : inScope Γ.length E.length t = true := by
  induction h with
  | var e => simpa [inScope] using e.bound
  | glob e _ => simp [inScope, List.getElem?_eq_some_iff.mp e |>.choose]
  | _ => simp [inScope, *] at *

theorem Ty.closed (h : Ty E [] t A) : Closed t := Term.closed h.scope

theorem Valid.checked (v : Valid E) (get : E[i]? = some b) :
    ∃ P, E.take i = P ∧ Valid P ∧ Checks P b.body b.ty := by
  induction v with
  | start => simp at get
  | @extend E d _ hc ih =>
    by_cases h : i < E.length
    · rw [List.getElem?_append_left h] at get
      rw [List.take_append_of_le_length (Nat.le_of_lt h)]
      exact ih get
    · have lt := (List.getElem?_eq_some_iff.mp get).choose
      simp at lt
      have eq : i = E.length := by omega
      subst i
      simp at get
      subst d
      exact ⟨E, by simp, by assumption, hc⟩

theorem Valid.closed {i : Nat} {b : Binding} (v : Valid E) (get : E[i]? = some b) :
    Closed b.ty ∧ Closed b.body := by
  obtain ⟨_,_,_,⟨_,h⟩,p⟩ := v.checked get
  exact ⟨h.closed, p.closed⟩

def Ren (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ ⦃i A⦄, Lookup Γ i A → Lookup Δ (ρ i) (rename ρ A)

theorem Ren.up (h : Ren Γ Δ ρ) (A : Term) : Ren (A :: Γ) (rename ρ A :: Δ) (upR ρ) := by
  have eq (a : Term) : rename (upR ρ) (shift 1 a) = shift 1 (rename ρ a) := by
    simp only [shift, rename_comp]
    rfl
  intro i B l
  cases l with
  | here => rw [eq]; exact .here
  | there k => rw [eq]; exact .there (h k)

theorem Ty.rename (h : Ty E Γ t A) (p : Ren Γ Δ ρ) :
    Ty E Δ (rename ρ t) (rename ρ A) := by
  induction h generalizing Δ ρ with
  | var l => exact .var (p l)
  | con => rw [signature_closed _ |>.rename]; exact .con
  | glob e cl => rw [cl.rename]; exact .glob e cl
  | univ => exact .univ
  | pi _ _ i j => exact .pi (i p) (j (p.up _))
  | lam _ _ i j => exact .lam (i p) (j (p.up _))
  | app _ _ i j => rw [rename_inst]; exact .app (i p) (j p)
  | conv _ eq i => exact .conv (i p) (eq.rename _)

theorem Ty.weaken (h : Ty E Γ t A) (B : Term) : Ty E (B :: Γ) (shift 1 t) (shift 1 A) :=
  h.rename (ρ := (· + 1)) (fun _ _ l => .there l)

def Subst (E : Env) (Γ Δ : Ctx) (σ : Nat → Term) :=
  ∀ ⦃i A⦄, Lookup Γ i A → Ty E Δ (σ i) (sub σ A)

theorem Subst.lift (h : Subst E Γ Δ σ) (A : Term) :
    Subst E (A :: Γ) (sub σ A :: Δ) (up σ) := by
  have eq (a : Term) : sub (up σ) (shift 1 a) = shift 1 (sub σ a) := by
    simp only [shift, sub_rename, rename_sub]
    rfl
  intro i B l
  cases l with
  | here => rw [eq]; exact .var .here
  | there k => rw [eq]; exact (h k).weaken _

theorem Ty.sub (h : Ty E Γ t A) (p : Subst E Γ Δ σ) : Ty E Δ (sub σ t) (sub σ A) := by
  induction h generalizing Δ σ with
  | var l => exact p l
  | con => rw [signature_closed _]; exact .con
  | glob e cl => rw [cl]; exact .glob e cl
  | univ => exact .univ
  | pi _ _ i j => exact .pi (i p) (j (p.lift _))
  | lam _ _ i j => exact .lam (i p) (j (p.lift _))
  | app _ _ i j => rw [sub_inst]; exact .app (i p) (j p)
  | conv _ eq i => exact .conv (i p) (eq.sub _)

theorem Ty.inst (h : Ty E (A :: Γ) t B) (p : Ty E Γ x A) :
    Ty E Γ (inst t x) (inst B x) := by
  apply h.sub
  intro i C l
  cases l with
  | here => rw [show Term.sub (push x Term.var) _ = _ from inst_shift _ _]; exact p
  | there k => rw [show Term.sub (push x Term.var) _ = _ from inst_shift _ _]; exact .var k

theorem Ty.changeDomain (h : Ty E (A :: Γ) t B) (e : Conv (defs E) A A') :
    Ty E (A' :: Γ) t B := by
  suffices p : Subst E (A :: Γ) (A' :: Γ) Term.var by simpa using h.sub p
  intro i C l
  rw [sub_var]
  cases l with
  | here => exact .conv (.var .here) (e.symm.rename (· + 1))
  | there k => exact .var (.there k)

end Oath
