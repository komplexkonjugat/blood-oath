import Oath.BIR.SliceLeaf

/- The consumer chooses four independent, transparent observations:
   domain of safety, a bound on every result, a condition for exactness,
   and a reference value. Live uses the intersection. In particular the
   condition for exactness cannot narrow either safety or substitution. -/
namespace Oath.BIR.Slice
open Term Model

structure Spec where
  params : List Ty
  result : Ty
  domain : Nat
  limit : Nat
  condition : Nat
  reference : Nat
  definitions : List (Nat × Term)

structure Meaning where
  domain : Inputs → Bool
  limit : Inputs → Nat
  condition : Inputs → Bool
  reference : Inputs → Nat

def Meaning.safe (s : Meaning) (xs : Inputs) := xs.all Arg.valid && s.domain xs
def Meaning.exactAt (s : Meaning) (xs : Inputs) := s.safe xs && s.condition xs
def Meaning.post (s : Meaning) (xs : Inputs) (n : Nat) :=
  n ≤ s.limit xs ∧ (s.condition xs = true → n = s.reference xs)

def family (b : Body) (f : Term) (zs : Formals) := b.family (sequences zs) f (numbers zs)

theorem sub_family (b : Body) :
    sub σ (family b f zs) = family b (sub σ f) (subst σ zs) := by
  rw [family,Body.sub_family,sub_sequences,sub_numbers]
  rfl

theorem family_denotes (l : Pins D) (calls : Computes D f call) (b : Body) (u : b.uniform)
    (xs : Inputs) :
    Loop.Denotation D (family b f (actual xs)) (b.run (views xs) call (scalars xs)) :=
  b.denotes l (l.sequences xs) calls (l.numbers xs) u

namespace Spec
variable (c : Spec)

def pinned (m : Module) := c.definitions.all fun d => decide (definitionAt m d.1 = some d.2)
def Equations (D : Defs) := ∀ d ∈ c.definitions, Red D (glob d.1) d.2
theorem equations (h : Derives [] m ps E) (p : c.pinned m = true) : c.Equations (interpretation E) :=
  fun d a => checked_def h (of_decide_eq_true (List.all_eq_true.mp p d a))

structure Interprets (c : Spec) (s : Meaning) : Prop where
  read : ∀ {D}, Pins D → c.Equations D → ∀ xs : Inputs, xs.map Arg.ty = c.params →
    Truth D (applyAll (glob c.domain) (actual xs)) (s.domain xs) ∧
    Denotes D (applyAll (glob c.limit) (actual xs)) (s.limit xs) ∧
    Truth D (applyAll (glob c.condition) (actual xs)) (s.condition xs) ∧
    Denotes D (applyAll (glob c.reference) (actual xs)) (s.reference xs)

def safe (zs : Formals) := conjunction (legal zs) (applyAll (glob c.domain) zs)
def exactAt (zs : Formals) := conjunction (c.safe zs) (applyAll (glob c.condition) zs)

def post (zs : Formals) :=
  lam N (andT (glob 23 ⋆ ♯0 ⋆ shift 1 (applyAll (glob c.limit) zs))
    (holdsT (shift 1 (applyAll (glob c.condition) zs)) ⇒'
      ident N ♯1 (shift 1 (shift 1 (applyAll (glob c.reference) zs)))))

def point (b : Body) (f : Term) (zs : Formals) :=
  glob 206 ⋆ c.safe zs ⋆ c.post zs ⋆ family b f zs

def entry (b : Body) (f : Term) := quantify c.params (c.point b f (formal c.params))

def live (b : Body) (f : Term) (xs : Inputs) :=
  glob 208 ⋆ c.exactAt (actual xs) ⋆ family b f (actual xs)

def comparison (a b : Body) (f g : Term) (zs : Formals) :=
  holdsT (c.safe zs) ⇒' (glob 216 ⋆ shift 1 (family a f zs) ⋆ shift 1 (family b g zs))

def equality (a b : Body) (f g : Term) :=
  quantify c.params (c.comparison a b f g (formal c.params))

theorem sub_safe (zs : Formals) : sub σ (c.safe zs) = c.safe (subst σ zs) := by
  simp only [safe,conjunction,sub,sub_legal,sub_applyAll]

theorem sub_post (zs : Formals) : sub σ (c.post zs) = c.post (subst σ zs) := by
  simp only [post,sub,sub_lift,sub_applyAll,andT,holdsT,ident,N,up]
  rfl

theorem sub_point (b : Body) (zs : Formals) :
    sub σ (c.point b f zs) = c.point b (sub σ f) (subst σ zs) := by
  simp only [point,sub,sub_safe,sub_post,sub_family]

theorem sub_comparison (a b : Body) (zs : Formals) :
    sub σ (c.comparison a b f g zs) = c.comparison a b (sub σ f) (sub σ g) (subst σ zs) := by
  simp only [comparison,holdsT,sub,sub_lift,sub_safe,sub_family]

theorem specialize {body : Formals → Term} {xs : Inputs}
    (l : Pins D) (h : Has D t (quantify c.params (body (formal c.params))))
    (closure : ∀ σ zs, sub σ (body zs) = body (subst σ zs))
    (ty : xs.map Arg.ty = c.params) : ∃ t', Has D t' (body (actual xs)) := by
  rw [← ty,← sub_var (quantify _ _)] at h
  obtain ⟨t',σ,p,q,_⟩ := l.specialize xs h
  rw [closure,q] at p
  exact ⟨t',p⟩

theorem post_sound (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (ty : xs.map Arg.ty = c.params) (h : Has D t (c.post (actual xs) ⋆ numeral n)) :
    s.post xs n := by
  obtain ⟨_,bound,test,answer⟩ := spec.read l eq xs ty
  let lim := applyAll (glob c.limit) (actual xs)
  let cond := applyAll (glob c.condition) (actual xs)
  let ref := applyAll (glob c.reference) (actual xs)
  have pair : Has D t (andT (glob 23 ⋆ numeral n ⋆ lim)
      (holdsT cond ⇒' shift 1 (ident N (numeral n) ref))) := by
    have undo (z : Term) : sub (up (push (numeral n) var)) (shift 1 (shift 1 z)) = shift 1 z := by
      rw [sub_lift]
      exact congrArg (shift 1) (inst_shift z _)
    have hh := h.cast (Conv.root .beta)
    simp only [inst,sub,undo,push,up] at hh
    change Has D t (andT (glob 23 ⋆ numeral n ⋆ inst (shift 1 lim) (numeral n))
      (holdsT (inst (shift 1 cond) (numeral n)) ⇒' shift 1 (ident N (numeral n) ref))) at hh
    rw [inst_shift,inst_shift] at hh
    exact hh
  obtain ⟨_,_,a,b⟩ := l.words.base.split_and pair
  refine ⟨l.words.base.le_elim a (.refl _) bound,?_⟩
  intro ok
  rw [ok] at test
  have result := b.applyPi (l.words.base.holds_intro test)
  rw [inst_shift] at result
  exact path_number result (.refl _) answer

end Spec
end Oath.BIR.Slice
