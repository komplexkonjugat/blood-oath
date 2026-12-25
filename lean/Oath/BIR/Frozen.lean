import Oath.BIR.Computation
import Oath.BIR.Signed

/- The consumer supplies the two transparent bodies and proves their
   mathematical meanings. Relocation and both root checks use the same
   checked graph. The entry quantifies over Nat; the representation guard
   must follow from the domain, including for the concrete witness. -/
namespace Oath.BIR
open Term Model

structure Frozen where
  name : List Nat
  domain : Term
  function : Term
  witness : Nat

namespace Frozen
variable (c : Frozen)

def Interprets (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ {D : Defs}, Signed D → ∀ n,
    Truth D (c.domain ⋆ numeral n) (dom n) ∧ Denotes D (c.function ⋆ numeral n) (value n)

def shape (p : Program) := p.name = c.name ∧ p.params = [.i64] ∧ p.result = .i64

instance (p : Program) : Decidable (c.shape p) := by unfold shape; infer_instance

def representation := some (Test.fits .i64 (.input 0))
def represented (t : Tree) := Tree.check representation t

def post := lam N (ident N ♯0 (glob 203 ⋆ ♯1))

def entry (t : Computation) :=
  N ⇒' (t.check representation).claim .frozen 204 .signed (arguments ♯0 Z) (glob 202 ⋆ ♯0) post

def live (t : Computation) :=
  let w := numeral c.witness
  (t.check representation).live 204 .signed (arguments w Z) (glob 202 ⋆ w)

-- Use the global offsets of the checked relocation. The two public
-- definitions and optional execution libraries precede all private imports.
def libraries (g : Graph) (loops recursive : Bool) :=
  g[0]?.any (fun b => b.deps.isEmpty && b.spec.length == 202) &&
  g[1]?.any (fun b => b.deps == [0] && b.spec.length == 2) &&
  (!loops || g[2]?.any (fun b => b.deps == [0] && b.spec.length == 17)) &&
  (!recursive || g[3]?.any (fun b => b.deps == [2] && b.spec.length == 21))

def rootsAt (g : Graph) (m : Module) (i : Nat) (p : Program) (t : Computation) :=
  let j := Graph.start g i
  g[i]?.any (fun b => b.spec.length == 2 && b.deps.head? == some 1 &&
    (!t.fueled || b.deps[1]? == some 2) && (!t.recursive || b.deps[2]? == some 3)) &&
  decide (c.witness ≤ 64 ∧ c.shape p ∧ definitionAt m 202 = some c.domain ∧
    definitionAt m 203 = some c.function ∧ theoremAt m j = some (entry t) ∧
    theoremAt m (j+1) = some (c.live t))

def validate (bytes : List Nat) (g : Graph) :=
  let m := Graph.statements g
  (linkRun .frozen bytes).any fun (p,t) =>
    libraries g t.fueled t.recursive && pinned m && signedPins m && t.extensions m 204 &&
    c.rootsAt g m (g.length-1) p t

def Returns (p : Program) (value : Nat → Nat) (a : Nat) :=
  a < 2^63 ∧ Completes p .frozen (inputs a 0) (.normal (value a))

structure Adequate (c : Frozen) (dom : Nat → Bool) (value : Nat → Nat) (p : Program) : Prop where
  signature : c.shape p
  point : ∀ a, dom a = true → Returns p value a
  admitted : dom c.witness = true ∧ Returns p value c.witness

private theorem instance_goal (h : Has D f (entry t)) (a : Nat) :
    Has D (f ⋆ numeral a) ((t.check representation).claim .frozen 204 .signed
      (arguments (numeral a) Z) (glob 202 ⋆ numeral a)
      (lam N (ident N ♯0 (glob 203 ⋆ shift 1 (numeral a))))) := by
  have root := h.applyPi (numeral_has D a)
  simp only [inst,post,ident,sub,Computation.sub_claim,arguments_sub,push,up,N,Z] at root
  exact root

theorem normal {t : Computation} (recovers : Computation.Matches p .frozen t)
    (h : ((t.check representation).run (inputs a 0) k).normal = true) :
    a < 2^63 ∧ Completes p .frozen (inputs a 0)
      (.normal ((t.check representation).run (inputs a 0) k).value) := by
  refine ⟨?_,Computation.normal recovers h⟩
  by_cases outside : a < 2^63
  · exact outside
  have deny (r : Result) : (if decide (a < 2^63) then r else Result.fault) = .fault :=
    ite_eq_right (fun test => outside (of_decide_eq_true test))
  have eq : (t.check representation).run (inputs a 0) k = .fault := by
    cases t <;> exact deny _
  rw [eq] at h
  contradiction

theorem sound {t : Computation} (l : Signed D) (spec : c.Interprets dom value)
    (pins : Computation.Pins D 204 t)
    (d : Red D (glob 202) c.domain) (s : Red D (glob 203) c.function)
    (shape : c.shape p) (recovers : Computation.Matches p .frozen t)
    (general : Has D f (entry t)) (witness : Has D g (c.live t)) :
    c.Adequate dom value p := by
  have domain (a : Nat) : Truth D (glob 202 ⋆ numeral a) (dom a) :=
    (d.conv.fn _).trans (spec l a).1
  have u := Computation.well_formed recovers representation
  have checked := pins.check representation
  have point (a : Nat) (h : dom a = true) : Returns p value a := by
    have ok := Computation.correct l.base checked (fun _ => l.onDomain) l.supported
      (arguments_denote D a 0) u (instance_goal general a) (domain a)
    obtain ⟨k,yes,_,res⟩ := ok.1 h
    let r := ((t.check representation).run (inputs a 0) k).value
    have eq : Has D _ (ident N (numeral r) (glob 203 ⋆ inst (shift 1 (numeral a)) (numeral r))) :=
      res.cast (.root .beta)
    rw [inst_shift] at eq
    have result : r = value a := path_number eq (.refl _) ((s.conv.fn _).trans (spec l a).2)
    rw [Returns,← result]
    exact normal recovers yes
  have liveProof := Computation.admitted l.base checked l.supported
    (arguments_denote D c.witness 0) u witness (domain c.witness)
  exact ⟨shape,point,liveProof.1,point c.witness liveProof.1⟩

theorem rootsAt_sound {t : Computation} (spec : c.Interprets dom value)
    (h : Derives [] m ps E) (l : Signed (interpretation E))
    (pins : Computation.Pins (interpretation E) 204 t)
    (r : Computation.Matches p .frozen t) (ok : c.rootsAt g m i p t = true) :
    Red (interpretation E) (glob 202) c.domain ∧ c.Adequate dom value p := by
  obtain ⟨_,sig,d,s,entryProof,liveProof⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact ⟨checked_def h d,c.sound l spec pins (checked_def h d) (checked_def h s)
    sig r (checked_root h entryProof) (checked_root h liveProof)⟩

theorem checkGraph_adequate (spec : c.Interprets dom value) (ok : checkGraph fuel g = true)
    (accept : c.validate bytes g = true) :
    ∃ p, decode bytes = some p ∧ c.Adequate dom value p := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,t,a,r,good⟩ := linked_run accept
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨_,lib⟩,signed⟩,pins⟩,roots⟩ := good
  have l := signed_of_checked h (library_of_checked h lib) signed
  exact ⟨p,a,(c.rootsAt_sound spec h l (Computation.pins_of_checked h pins) r roots).2⟩

/-- A disagreeing execution on the approved domain rules out *every*
    checked graph for this specification and envelope. -/
theorem refuse_mismatch (spec : c.Interprets dom value) (dec : decode bytes = some p)
    (inside : dom x = true) (fin : Executes p .frozen (inputs x 0) o)
    (wrong : o ≠ .normal (value x)) (ok : checkGraph fuel g = true) :
    c.validate bytes g = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨q,h,good⟩ := c.checkGraph_adequate spec ok accepted
  cases Option.some.inj (h.symm.trans dec)
  exact wrong ((good.point x inside).2.2.2 _ fin)

end Frozen
end Oath.BIR
