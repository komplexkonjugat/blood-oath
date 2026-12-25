import Oath.BIR.Contract
import Oath.BIR.SliceDecode
import Oath.BIR.SliceArguments

/- The callee run is a transparent definition at the end of the reused
   scalar module. Recover it independently from the body at the actual
   definition id, then check its two relocated theorems. Neither the name
   of a helper nor a successful run at the witness implies coverage. -/
namespace Oath.BIR.Slice
open Term Model

def meanContract (q : Program) : Contract :=
  { name := q.name, word := .u32, domain := .lt (.input 0) (.input 1), defined := none,
    post := .mean, witness := (0,1), compact := true }

def leafCode (t : Tree) := lam N (lam N (t.code (.compact 32) (arguments ♯1 ♯0)))

def leafRun (t : Tree) : Oracle := fun i j => t.eval (inputs i j)

theorem leaf_denotes (l : Pins D) (defn : Red D f (leafCode t)) :
    Computes D f (leafRun t) := by
  intro a b i j x y
  refine ((Conv.arg _ x).app y).trans ((two defn _ _).conv.trans ?_)
  rw [Tree.sub_code,arguments_sub]
  exact l.words.base.tree (enc := .compact 32) ⟨by nofun,l.words.mul⟩ (arguments_denote D i j) t

inductive Callee where
  | absent
  | linked (target : Nat) (program : Program) (tree : Tree) (slot : Nat)
  deriving Repr, DecidableEq

namespace Callee

def select (p : Image) (g : Graph) (root : Nat) : Option Callee := do
  match p.leaves with
  | [] => return .absent
  | [(target,_)] =>
    let q ← p.leaves.lookup target
    let t ← reconstruct q .contract
    let [_,_,i] := (← g[root]?).deps | none
    let part ← g[i]?
    guard (part.deps = [0] ∧ (part.spec.length = 3 ∨ part.spec.length = 4))
    return .linked target q t (Graph.start g i + part.spec.length - 1)
  | _ => none

def id : Callee → Option Nat
  | .absent => none
  | .linked j .. => some j

def code : Callee → Term
  | .absent => lam N (lam N (glob 97))
  | .linked _ _ _ i => glob i

theorem closed (c : Callee) : Closed c.code := by intro σ; cases c <;> rfl

def run : Callee → Oracle
  | .absent => fun _ _ => .fault
  | .linked _ _ t _ => leafRun t

def validate (p : Image) (m : Module) : Callee → Bool
  | .absent => p.leaves.isEmpty
  | .linked j q t i =>
    let c := meanContract q
    decide (p.leaves.lookup j = some q ∧ c.shape q ∧ reconstruct q .contract = some t ∧
      definitionAt m i = some (leafCode t) ∧ theoremAt m (i-2) = some (c.entry (.scalar t)) ∧
      theoremAt m (i-1) = some (c.live (.scalar t)))

def Verified (p : Image) : Callee → Prop
  | .absent => p.leaves = []
  | .linked j q _ _ => p.leaves.lookup j = some q ∧ (meanContract q).Adequate q

-- A represented call made under the proved precondition really has a
-- normal return, and the complete widened-average contract holds there.
theorem covered (v : Verified p (.linked j q t i)) (hx : x < 2^32) (hy : y < 2^32)
    (lt : x < y) : ∃ n, BIR.Completes q .contract (args x y) (.normal n) ∧ Mean x y n := by
  have h := (v.2.point x y ⟨hx,hy⟩).1 (decide_eq_true lt)
  exact h

theorem sound (h : Derives [] m ps E) (l : Pins (interpretation E))
    (ok : validate p m c = true) :
    Verified p c ∧ Computes (interpretation E) c.code c.run ∧ Implements p c.id c.run := by
  cases c with
  | absent =>
    refine ⟨List.isEmpty_iff.mp ok,?_,by intro i; nofun⟩
    intro a b _ _ _ _
    exact (two (Red.refl (a := code absent)) a b).conv.trans (l.words.base .fault).conv
  | linked j q t i =>
    obtain ⟨lookup,shape,recovered,body,entry,live⟩ := of_decide_eq_true ok
    have sig := (meanContract q).sound (t := .scalar t) l.words.base ⟨by nofun,l.words.mul⟩
      ⟨by nofun,by nofun⟩ shape (show 0 < 2^32 ∧ 1 < 2^32 by decide)
      recovered (checked_root h entry) (checked_root h live)
    refine ⟨⟨lookup,sig⟩,leaf_denotes l (checked_def h body),?_⟩
    intro id target x y n _ _ _ success
    cases target
    refine ⟨q,lookup,?_⟩
    change t.eval (inputs x y) = .returned n at success
    have fin := normal_execution (x := inputs x y) (c := none) recovered
      (show (t.eval (inputs x y)).normal = true by rw [success]; rfl)
    change BIR.Completes q .contract (inputs x y) (.normal (t.eval (inputs x y)).value) at fin
    rw [success] at fin
    exact fin.1

end Callee
end Oath.BIR.Slice
