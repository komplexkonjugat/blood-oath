import Oath.BIR.SliceDenotation

/- A concrete witness has one typed argument per formal. The quantified
   theorem ranges over the mathematical lists and naturals, without the
   replay VM's allocation and step limits. A static length is an equality
   in the input domain, independent of the wire decoder's type check. -/
namespace Oath.BIR.Slice
open Term Model

inductive Arg where
  | u32 (n : Nat)
  | u64 (n : Nat)
  | view (count : Option Nat) (xs : List Nat)
  deriving Repr, DecidableEq

def Arg.ty : Arg → Ty
  | .u32 _ => .u32
  | .u64 _ => .u64
  | .view n _ => .view n

def Arg.value : Arg → Nat
  | .u32 n | .u64 n => n
  | .view .. => 0

def Arg.elements : Arg → List Nat
  | .view _ xs => xs
  | _ => []

def Arg.valid : Arg → Bool
  | .u32 n => decide (n < 2^32)
  | .u64 n => decide (n < 2^64)
  | .view count xs => represented xs && decide (xs.length < 2^64) &&
      count.all (fun n => decide (xs.length = n))

def Arg.code : Arg → Term
  | .u32 n | .u64 n => compact n
  | .view _ xs => compactList xs

abbrev Inputs := List Arg
abbrev Formals := List (Ty × Term)
def actual (xs : Inputs) : Formals := xs.map fun x => (x.ty,x.code)
def views (xs : Inputs) : Views := fun i => (xs[i]?.map Arg.elements).getD []
def scalars (xs : Inputs) : Nat → Nat := fun i => (xs[i]?.map Arg.value).getD 0

def sequences (zs : Formals) : Terms := fun i =>
  match zs[i]? with | some (.view _,t) => t | _ => nil

def numbers (zs : Formals) : Terms := fun i =>
  match zs[i]? with | some (.view _,_) | none => Z | some (_,t) => t

def inputType : Ty → Term
  | .view _ => lists
  | _ => N

def requirement (ty : Ty) (t : Term) :=
  let wordList := conjunction (glob 385 ⋆ t) (within 64 (size t))
  match ty with
  | .view none => wordList
  | .view (some n) => conjunction wordList (glob 37 ⋆ size t ⋆ compact n)
  | _ => within ty.width t

def legal : Formals → Term
  | [] => Y
  | (ty,t)::ts => conjunction (requirement ty t) (legal ts)

def applyAll (f : Term) (zs : Formals) := zs.foldl (fun g z => g ⋆ z.2) f
def formal : List Ty → Formals
  | [] => []
  | t::ts => (t,var ts.length) :: formal ts

def quantify (tys : List Ty) (body : Term) := tys.foldr (fun ty t => inputType ty ⇒' t) body
def subst (σ : Terms) (zs : Formals) := zs.map fun z => (z.1,sub σ z.2)

theorem sub_sequences (σ : Terms) (zs : Formals) :
    replace σ (sequences zs) = sequences (subst σ zs) := by
  funext i
  simp only [replace,sequences,subst,List.getElem?_map]
  cases zs[i]? with
  | none => rfl
  | some z => obtain ⟨ty,t⟩ := z; cases ty <;> rfl

theorem sub_numbers (σ : Terms) (zs : Formals) :
    replace σ (numbers zs) = numbers (subst σ zs) := by
  funext i
  simp only [replace,numbers,subst,List.getElem?_map]
  cases zs[i]? with
  | none => rfl
  | some z => obtain ⟨ty,t⟩ := z; cases ty <;> rfl

theorem sub_requirement (ty : Ty) : sub σ (requirement ty t) = requirement ty (sub σ t) := by
  cases ty <;> try rfl
  rename_i count
  cases count <;> simp only [requirement,conjunction,within,lessEq,cap,size,N,sub,sub_numeral,sub_compact]

theorem sub_legal (zs : Formals) : sub σ (legal zs) = legal (subst σ zs) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨ty,t⟩ := z
    rw [legal]
    simp only [sub,sub_requirement,ih]
    rfl

theorem sub_applyAll (zs : Formals) : sub σ (applyAll f zs) = applyAll (sub σ f) (subst σ zs) := by
  induction zs generalizing f with
  | nil => rfl
  | cons z zs ih => exact ih (f := f ⋆ z.2)

namespace Pins
variable {D : Defs} (l : Pins D)
include l

theorem sequences (xs : Inputs) : Represents D (Slice.sequences (actual xs)) (views xs) := by
  intro i
  simp only [Slice.sequences,actual,views,List.getElem?_map]
  cases xs[i]? with
  | none => exact .refl _
  | some a => cases a <;> first | exact .refl _ | exact l.sequence _

theorem numbers (xs : Inputs) : ∀ i, Denotes D (Slice.numbers (actual xs) i) (scalars xs i) := by
  intro i
  simp only [Slice.numbers,actual,scalars,List.getElem?_map]
  cases xs[i]? with
  | none => exact .refl _
  | some a => cases a <;> first | exact .refl _ | exact l.number _

theorem input (a : Arg) (σ : Terms) : Has D a.code (sub σ (inputType a.ty)) := by
  cases a with
  | u32 n | u64 n => exact (numeral_has D n).change (l.number n).symm
  | view _ xs => exact (quote_has D xs).change (l.sequence xs).symm

theorem requirement (a : Arg) : Truth D (Slice.requirement a.ty a.code) a.valid := by
  cases a with
  | u32 n => exact l.words.base.fits (bits := 32) (l.number n) (.refl _)
  | u64 n => exact l.words.base.fits (bits := 64) (l.number n) (.refl _)
  | view count xs =>
    have len := l.length (l.sequence xs)
    have h := l.words.base.both (l.elements (l.sequence xs))
      (l.words.base.fits (bits := 64) len (.refl _))
    cases count with
    | none =>
      simp only [Arg.valid,Option.all_none,Bool.and_true]
      exact h
    | some n => exact l.words.base.both h (l.words.base.same len (l.number n))

theorem legal (xs : Inputs) : Truth D (Slice.legal (actual xs)) (xs.all Arg.valid) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact l.words.base.both (l.requirement a) ih

-- Instantiate even a mixed telescope in declaration order. The suffix
-- of σ is untouched; the new de Bruijn indices point at the quoted data.
theorem specialize (xs : Inputs) (h : Has D f (sub σ (quantify (xs.map Arg.ty) body))) :
    ∃ t τ, Has D t (sub τ body) ∧ subst τ (formal (xs.map Arg.ty)) = actual xs ∧
      ∀ i, τ (i+xs.length) = σ i := by
  induction xs generalizing f σ with
  | nil => exact ⟨f,σ,h,rfl,fun _ => rfl⟩
  | cons a xs ih =>
    change Has D f (sub σ (inputType a.ty ⇒' quantify (xs.map Arg.ty) body)) at h
    obtain ⟨t,τ,good,prev,suffix⟩ := ih (h.ap (l.input a σ))
    refine ⟨t,τ,good,?_,?_⟩
    · have eq : τ xs.length = a.code := by simpa only [Nat.zero_add,push] using suffix 0
      simp only [List.map_cons,formal,List.length_map,subst,sub,eq,actual] at prev ⊢
      rw [prev]
    · intro i
      rw [List.length_cons,show i + (xs.length+1) = i+1+xs.length by omega,suffix]
      rfl

end Pins
end Oath.BIR.Slice
