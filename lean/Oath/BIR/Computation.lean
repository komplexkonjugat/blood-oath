import Oath.BIR.Loop

/- Shared consumer interface. A scalar claim uses Correct/OnDomain
   and Admitted directly. In an equality a scalar becomes a constant
   family; each loop keeps its own existential number of visits. -/
namespace Oath.BIR
open Term Model

inductive Computation where
  | scalar (tree : Tree)
  | loop (body : Loop.Body)
  deriving Repr, DecidableEq

namespace Computation

def recover (p : Program) (mode : Mode) : Option Computation :=
  if p.loop.isSome then (Loop.recover p mode).map loop
  else (reconstruct p mode).map scalar

def Matches (p : Program) (mode : Mode) : Computation → Prop
  | .scalar t => reconstruct p mode = some t
  | .loop b => Loop.recover p mode = some b

theorem matched (r : recover p mode = some t) : Matches p mode t := by
  unfold recover at r
  split at r <;> obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp r <;> exact a

def isLoop : Computation → Bool
  | .loop _ => true
  | .scalar _ => false

def uniform : Computation → Prop
  | .scalar _ => True
  | .loop b => b.uniform

def check (c : Option Test) : Computation → Computation
  | .scalar t => .scalar (Tree.check c t)
  | .loop b => .loop (b.check c)

theorem check_isLoop (t : Computation) (c : Option Test) : (t.check c).isLoop = t.isLoop := by
  cases t <;> rfl

theorem well_formed (r : Matches p mode t) (c : Option Test) : (t.check c).uniform := by
  cases t with
  | scalar => trivial
  | loop b => exact b.check_uniform (Loop.uniform_of_recover r) c

def run (x : Nat → Nat) (k : Nat) : Computation → Result
  | .scalar t => t.eval x
  | .loop b => b.run x k

def code (base : Nat) (enc : Encoding) (ρ : Nat → Term) : Computation → Term
  | .scalar t => t.code enc ρ
  | .loop b => b.family base enc ρ

def family (base : Nat) (enc : Encoding) (ρ : Nat → Term) : Computation → Term
  | .scalar t => lam N (shift 1 (t.code enc ρ))
  | .loop b => b.family base enc ρ

def claim (t : Computation) (mode : Mode) (base : Nat) (enc : Encoding)
    (ρ : Nat → Term) (d post : Term) :=
  let head := match mode with
    | .contract => if t.isLoop then base+5 else 105
    | .frozen => if t.isLoop then base+4 else 198
  glob head ⋆ d ⋆ post ⋆ t.code base enc ρ

def live (t : Computation) (base : Nat) (enc : Encoding) (ρ : Nat → Term) (d : Term) :=
  glob (if t.isLoop then base+6 else 101) ⋆ d ⋆ t.code base enc ρ

theorem sub_code (t : Computation) :
    sub σ (t.code base enc ρ) = t.code base enc (fun i => sub σ (ρ i)) := by
  cases t <;> simp only [code,Tree.sub_code,Loop.Body.sub_family]

theorem sub_claim (t : Computation) :
    sub σ (t.claim mode base enc ρ d post) =
      t.claim mode base enc (fun i => sub σ (ρ i)) (sub σ d) (sub σ post) := by
  simp only [claim,sub,sub_code]

theorem sub_family (t : Computation) :
    sub σ (t.family base enc ρ) = t.family base enc (fun i => sub σ (ρ i)) := by
  cases t with
  | scalar t =>
    have lift (z : Term) : sub (up σ) (shift 1 z) = shift 1 (sub σ z) := by
      simp only [shift,sub_rename,rename_sub]
      rfl
    simp only [family,sub,lift,Tree.sub_code,N]
  | loop => exact Loop.Body.sub_family _

variable {D : Defs} {enc : Encoding} {t : Computation} {mode : Mode}
  {ρ : Nat → Term} {x : Nat → Nat}

theorem family_denotes (L : Library D) (pins : Loop.Pins D base) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : t.uniform) :
    Loop.Denotation D (t.family base enc ρ) (fun k => t.run x k) := by
  cases t with
  | scalar t =>
    intro k
    have eq : Conv D (lam N (shift 1 (t.code enc ρ)) ⋆ numeral k)
        (inst (shift 1 (t.code enc ρ)) (numeral k)) := .root .beta
    rw [inst_shift] at eq
    exact eq.trans (L.tree e args t)
  | loop b => exact b.denotes L pins e args u

theorem admitted (L : Library D) (pins : t.isLoop → Loop.Pins D base) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : t.uniform)
    (h : Has D f (t.live base enc ρ d)) (dom : Truth D d a) :
    a = true ∧ ∃ k, (t.run x k).normal = true := by
  cases t with
  | scalar t =>
    obtain ⟨yes,n⟩ := L.admitted h dom (L.tree e args t)
    exact ⟨yes,0,n⟩
  | loop b =>
    exact (pins rfl).live L h dom (b.denotes L (pins rfl) e args u)

theorem correct (L : Library D) (pins : t.isLoop → Loop.Pins D base)
    (onDomain : mode = .frozen → Red D (glob 198) onDomainBody) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : t.uniform)
    (h : Has D f (t.claim mode base enc ρ d P)) (dom : Truth D d a) :
    (a = true → ∃ k, (t.run x k).normal = true ∧
      ∃ y, Has D y (P ⋆ numeral (t.run x k).value)) ∧
    (mode = .contract → a = false → (t.run x 0).excluded = true) := by
  cases t with
  | scalar t =>
    have den := L.tree e args t
    cases mode with
    | contract =>
      obtain ⟨n,d,p⟩ := L.correct h dom den
      refine ⟨fun ok => ⟨0,n.trans ok,p ok⟩,?_⟩
      rintro _ rfl; exact d
    | frozen =>
      refine ⟨?_,by nofun⟩
      rintro rfl
      exact ⟨0,L.onDomain (onDomain rfl) h dom den⟩
  | loop b =>
    have den := b.denotes L (pins rfl) e args u
    cases mode with
    | contract =>
      obtain ⟨yes,no⟩ := (pins rfl).exactRun L h dom den
      exact ⟨yes,fun _ => no⟩
    | frozen =>
      refine ⟨?_,by nofun⟩
      rintro rfl
      exact (pins rfl).terminates L h dom den

theorem normal (r : Matches p mode t) (h : ((t.check c).run x k).normal = true) :
    Completes p mode x (.normal ((t.check c).run x k).value) := by
  cases t with
  | scalar => exact normal_execution r h
  | loop => exact Loop.normal_execution r h

theorem denied (r : Matches p .contract t) (h : ((t.check c).run x 0).excluded = true) :
    Completes p .contract x .denied := by
  cases t with
  | scalar => exact denied_execution r h
  | loop => exact Loop.denied_execution r h

end Computation

def linkRun (mode : Mode) (bytes : List Nat) : Option (Program × Computation) := do
  let p ← decode bytes
  return (p,← Computation.recover p mode)

theorem linked_run (ok : (linkRun mode bytes).any check = true) :
    ∃ p t, decode bytes = some p ∧ Computation.Matches p mode t ∧ check (p,t) = true := by
  unfold linkRun at ok
  cases a : decode bytes with
  | none => simp [a] at ok
  | some p =>
    cases b : Computation.recover p mode with
    | none => simp [a,b] at ok
    | some t => exact ⟨p,t,rfl,Computation.matched b,by simp [a,b] at ok; exact ok⟩

end Oath.BIR
