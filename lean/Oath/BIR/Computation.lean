import Oath.BIR.StructuredDenotation
import Oath.BIR.CallDenotation

/- Shared consumer interface. A scalar claim uses Correct/OnDomain
   and Admitted directly. In an equality a scalar becomes a constant
   family; loops and calls keep independent existential witnesses. -/
namespace Oath.BIR
open Term Model

inductive Computation where
  | scalar (tree : Tree)
  | loop (body : Loop.Body)
  | structured (path : Structured.Path)
  | calls (body : Calls.Body)
  deriving Repr, DecidableEq

namespace Computation

def recover (p : Program) (mode : Mode) : Option Computation :=
  if p.plans.length > 1 ∨ p.owned then (Structured.recover p mode).map structured
  else if p.loop.isSome then (Loop.recover p mode).map loop
  else if p.recursive.isSome then (Calls.recover p mode).map calls
  else (reconstruct p mode).map scalar

def Matches (p : Program) (mode : Mode) : Computation → Prop
  | .scalar t => reconstruct p mode = some t
  | .loop b => Loop.recover p mode = some b
  | .structured b => Structured.recover p mode = some b
  | .calls b => Calls.recover p mode = some b

theorem matched (r : recover p mode = some t) : Matches p mode t := by
  unfold recover at r
  repeat' first | split at r | (obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp r; exact a)

def fueled : Computation → Bool
  | .scalar _ => false
  | _ => true

def recursive : Computation → Bool
  | .calls _ => true
  | _ => false

structure Pins (D : Defs) (base : Nat) (t : Computation) : Prop where
  loops : t.fueled → Loop.Pins D base
  calls : t.recursive → Calls.Pins D (base+17)

def extensions (m : Module) (base : Nat) (t : Computation) :=
  decide ((t.fueled = true → Loop.pinned m base = true) ∧
    (t.recursive = true → Calls.pinned m (base+17) = true))

theorem pins_of_checked (h : Derives [] m ps E) (p : extensions m base t = true) :
    Pins (interpretation E) base t := by
  obtain ⟨a,b⟩ := of_decide_eq_true p
  exact ⟨fun u => Loop.pins_of_checked h (a u), fun u => Calls.pins_of_checked h (b u)⟩

def uniform : Computation → Prop
  | .scalar _ => True
  | .loop b => b.uniform
  | .structured _ => True
  | .calls _ => True

def check (c : Option Test) : Computation → Computation
  | .scalar t => .scalar (Tree.check c t)
  | .loop b => .loop (b.check c)
  | .structured b => .structured (b.check c)
  | .calls b => .calls (b.check c)

theorem Pins.check {t : Computation} (h : Pins D base t) (c : Option Test) :
    Pins D base (t.check c) := by
  cases t <;> exact ⟨h.loops,h.calls⟩

theorem well_formed (r : Matches p mode t) (c : Option Test) : (t.check c).uniform := by
  cases t with
  | scalar | structured | calls => trivial
  | loop b => exact b.check_uniform (Loop.uniform_of_recover r) c

def run (x : Nat → Nat) (k : Nat) : Computation → Result
  | .scalar t => t.eval x
  | .loop b => b.run x k
  | .structured b => b.run x k
  | .calls b => b.run x k

def code (base : Nat) (enc : Encoding) (ρ : Nat → Term) : Computation → Term
  | .scalar t => t.code enc ρ
  | .loop b => b.family base enc ρ
  | .structured b => b.family base enc ρ
  | .calls b => b.family (base+17) enc ρ

def family (base : Nat) (enc : Encoding) (ρ : Nat → Term) : Computation → Term
  | .scalar t => lam N (shift 1 (t.code enc ρ))
  | .loop b => b.family base enc ρ
  | .structured b => b.family base enc ρ
  | .calls b => b.family (base+17) enc ρ

def claim (t : Computation) (mode : Mode) (base : Nat) (enc : Encoding)
    (ρ : Nat → Term) (d post : Term) :=
  let head := match mode with
    | .contract => if t.fueled then base+5 else 105
    | .frozen => if t.fueled then base+4 else 198
  glob head ⋆ d ⋆ post ⋆ t.code base enc ρ

def live (t : Computation) (base : Nat) (enc : Encoding) (ρ : Nat → Term) (d : Term) :=
  glob (if t.fueled then base+6 else 101) ⋆ d ⋆ t.code base enc ρ

theorem sub_code (t : Computation) :
    sub σ (t.code base enc ρ) = t.code base enc (fun i => sub σ (ρ i)) := by
  cases t <;> simp only [code,Tree.sub_code,Loop.Body.sub_family,Structured.Path.sub_family,
    Calls.Body.sub_family]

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
  | structured => exact Structured.Path.sub_family _
  | calls => exact Calls.Body.sub_family _

variable {D : Defs} {enc : Encoding} {t : Computation} {mode : Mode}
  {ρ : Nat → Term} {x : Nat → Nat}

theorem family_denotes (L : Library D) (pins : Pins D base t) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : t.uniform) :
    Loop.Denotation D (t.family base enc ρ) (fun k => t.run x k) := by
  cases t with
  | scalar t =>
    intro k
    have eq : Conv D (lam N (shift 1 (t.code enc ρ)) ⋆ numeral k)
        (inst (shift 1 (t.code enc ρ)) (numeral k)) := .root .beta
    rw [inst_shift] at eq
    exact eq.trans (L.tree e args t)
  | loop b => exact b.denotes L (pins.loops rfl) e args u
  | structured b => exact b.denotes L (pins.loops rfl) e args
  | calls b => exact b.denotes L (pins.calls rfl) e args

theorem admitted (L : Library D) (pins : Pins D base t) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : t.uniform)
    (h : Has D f (t.live base enc ρ d)) (dom : Truth D d a) :
    a = true ∧ ∃ k, (t.run x k).normal = true := by
  cases t with
  | scalar t =>
    obtain ⟨yes,n⟩ := L.admitted h dom (L.tree e args t)
    exact ⟨yes,0,n⟩
  | loop | structured | calls => exact (pins.loops rfl).live L h dom (family_denotes L pins e args u)

theorem correct (L : Library D) (pins : Pins D base t)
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
  | loop | structured | calls =>
    have den := family_denotes L pins e args u
    cases mode with
    | contract =>
      obtain ⟨yes,no⟩ := (pins.loops rfl).exactRun L h dom den
      exact ⟨yes,fun _ => no⟩
    | frozen =>
      refine ⟨?_,by nofun⟩
      rintro rfl
      exact (pins.loops rfl).terminates L h dom den

theorem normal (r : Matches p mode t) (h : ((t.check c).run x k).normal = true) :
    Completes p mode x (.normal ((t.check c).run x k).value) := by
  cases t with
  | scalar => exact normal_execution r h
  | loop => exact Loop.normal_execution r h
  | structured => exact Structured.normal_execution r h
  | calls => exact Calls.normal_execution r h

theorem denied (r : Matches p .contract t) (h : ((t.check c).run x 0).excluded = true) :
    Completes p .contract x .denied := by
  cases t with
  | scalar => exact denied_execution r h
  | loop => exact Loop.denied_execution r h
  | structured => exact Structured.denied_execution r h
  | calls => exact Calls.denied_execution r h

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
