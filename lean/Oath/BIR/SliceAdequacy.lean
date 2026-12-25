import Oath.BIR.SliceSpec

/- The final two theorems use the selected run, with no free contract
   assumption. Check the relocated scalar roots separately, interpret
   the specification and run, extract a finite witness and erase it by
   simulation into the unbounded BIR transition system. -/
namespace Oath.BIR.Slice
open Term Model

structure Request where
  name : List Nat
  leaf : Option (List Nat)
  witness : Inputs

def Callee.name : Callee → Option (List Nat)
  | .absent => none
  | .linked _ q .. => some q.name

structure Linked where
  image : Image
  callee : Callee
  body : Body

def linkRun (bytes : List Nat) (g : Graph) (root : Nat) : Option Linked := do
  let p ← decode bytes
  let c ← Callee.select p g root
  return ⟨p,c,← recover p.main c.id⟩

theorem any_ok {o : Option α} (ok : o.any check = true) : ∃ w, o = some w ∧ check w = true := by
  cases o with
  | none => contradiction
  | some w => exact ⟨w,rfl,ok⟩

theorem linked (ok : (linkRun bytes g root).any check = true) :
    ∃ p c b, decode bytes = some p ∧ recover p.main c.id = some b ∧ check ⟨p,c,b⟩ = true := by
  unfold linkRun at ok
  obtain ⟨w,hw,hc⟩ := any_ok ok
  obtain ⟨p,d,h⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,r,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨p,c,b,d,r,hc⟩

def returns (p : Image) (xs : Inputs) (n : Nat) :=
  Completes p (views xs) (scalars xs) (.normal n)

theorem normal (r : recover p.main target = some b) (calls : Implements p target call)
    (ok : (b.run (views xs) call (scalars xs) k).normal = true) :
    returns p xs (b.run (views xs) call (scalars xs) k).value := by
  cases e : b.run (views xs) call (scalars xs) k <;> rw [e] at ok
  · exact recover_sound r calls e
  all_goals contradiction

namespace Spec
variable (c : Spec)

def matchesRequest (request : Request) (p : Image) (a : Callee) :=
  p.main.name = request.name ∧ a.name = request.leaf ∧
  p.main.params = c.params ∧ p.main.result = c.result ∧ request.witness.map Arg.ty = c.params

instance (r : Request) (p : Image) (a : Callee) : Decidable (c.matchesRequest r p a) := by
  unfold matchesRequest
  infer_instance

def roots (request : Request) (g : Graph) (m : Module) (i : Nat) (l : Linked) :=
  let j := Graph.start g i
  g[i]?.any (fun seg => seg.spec.length == 2) &&
    l.callee.validate l.image m &&
    decide (c.matchesRequest request l.image l.callee ∧
      theoremAt m j = some (c.entry l.body l.callee.code) ∧
      theoremAt m (j+1) = some (c.live l.body l.callee.code request.witness))

def validate (r : Request) (bytes : List Nat) (g : Graph) :=
  let m := Graph.statements g
  let i := g.length-1
  (linkRun bytes g i).any fun l => Slice.pinned m && c.pinned m && c.roots r g m i l

def Returns (s : Meaning) (p : Image) (xs : Inputs) := ∃ n, returns p xs n ∧ s.post xs n

structure Adequate (c : Spec) (r : Request) (s : Meaning) (p : Image) : Prop where
  signature : ∃ a, c.matchesRequest r p a ∧ a.Verified p
  point : ∀ xs : Inputs, xs.map Arg.ty = c.params → s.safe xs = true → Returns s p xs
  admitted : s.exactAt r.witness = true ∧ Returns s p r.witness

theorem safe_denotes (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (ty : xs.map Arg.ty = c.params) : Truth D (c.safe (actual xs)) (s.safe xs) :=
  l.words.base.both (l.legal xs) (spec.read l eq xs ty).1

theorem sound (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (sig : c.matchesRequest request p a) (r : recover p.main a.id = some b)
    (leaf : a.Verified p) (den : Computes D a.code a.run) (calls : Implements p a.id a.run)
    (entryProof : Has D u (c.entry b a.code))
    (liveProof : Has D v (c.live b a.code request.witness)) :
    c.Adequate request s p := by
  have u := uniform_of_recover r
  have point (xs : Inputs) (ty : xs.map Arg.ty = c.params) (ok : s.safe xs = true) :
      Returns s p xs := by
    obtain ⟨_,proof⟩ := c.specialize (body := c.point b a.code) l entryProof
      (fun σ zs => by rw [sub_point,a.closed σ]) ty
    have inside := c.safe_denotes l eq spec ty
    rw [ok] at inside
    obtain ⟨_,fin,_,post⟩ := l.loop.terminates l.words.base proof inside
      (family_denotes l den b u xs)
    exact ⟨_,normal r calls fin,c.post_sound l eq spec ty post⟩
  have ty := sig.2.2.2.2
  have witness : Truth D (c.exactAt (actual request.witness)) (s.exactAt request.witness) :=
    l.words.base.both (c.safe_denotes l eq spec ty) (spec.read l eq _ ty).2.2.1
  have live := (l.loop.live l.words.base liveProof witness (family_denotes l den b u _)).1
  exact ⟨⟨a,sig,leaf⟩,point,live,point _ ty (Bool.and_eq_true_iff.mp live).1⟩

theorem roots_sound (h : Derives [] m ps E) (l : Pins (interpretation E))
    (eq : c.Equations (interpretation E)) (spec : c.Interprets s)
    (r : recover p.main a.id = some b) (ok : c.roots request g m i ⟨p,a,b⟩ = true) :
    c.Adequate request s p ∧ Computes (interpretation E) a.code a.run ∧ Implements p a.id a.run := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨leaf,den,calls⟩ := Callee.sound h l (Bool.and_eq_true_iff.mp head).2
  obtain ⟨sig,entryProof,liveProof⟩ := of_decide_eq_true tail
  exact ⟨c.sound l eq spec sig r leaf den calls (checked_root h entryProof)
    (checked_root h liveProof),den,calls⟩

theorem checkGraph_adequate (spec : c.Interprets s) (ok : checkGraph fuel g = true)
    (accept : c.validate request bytes g = true) :
    ∃ p, decode bytes = some p ∧ c.Adequate request s p := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,a,b,dec,r,good⟩ := linked accept
  obtain ⟨pins,roots⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨lib,defs⟩ := Bool.and_eq_true_iff.mp pins
  exact ⟨p,dec,(c.roots_sound h (pins_of_checked h lib) (c.equations h defs) spec r roots).1⟩

/-- A failing real path, including any proof gap or nested denial, rules
    out every checked graph for these bytes and the approved domain. -/
theorem refuse (spec : c.Interprets s) (dec : decode bytes = some p)
    (ty : xs.map Arg.ty = c.params) (inside : s.safe xs = true)
    (fin : Executes p (views xs) (scalars xs) o)
    (wrong : ∀ n, s.post xs n → o ≠ .normal n) (ok : checkGraph fuel g = true) :
    c.validate request bytes g = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨q,h,good⟩ := c.checkGraph_adequate spec ok accepted
  cases Option.some.inj (h.symm.trans dec)
  obtain ⟨n,done,hp⟩ := good.point xs ty inside
  exact wrong n hp (done.2.2 _ fin)

end Spec
end Oath.BIR.Slice
