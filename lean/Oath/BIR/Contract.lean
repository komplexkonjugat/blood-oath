import Oath.BIR.Computation

/- The consumer chooses the contract. Predicates may mention the result
   (variable 0) and one or two inputs (variables 1 and 2). The specialized
   Mean binder in the existing library entails all five conjuncts. -/
namespace Oath.BIR
open Term Model

inductive Post where
  | predicate (c : Test)
  | mean

-- Check the consumer's indices before substituting the input tuple.
-- Larger literals and witnesses need a separate binary quotation.
def Expr.inScope (arity : Nat) : Expr → Bool
  | .input i => i < arity
  | .field _ | .get .. => false
  | .lit n => n ≤ 64
  | .add a b | .sub a b | .mul a b | .rem a b | .shr a b => a.inScope arity && b.inScope arity
  | .zip _ w a b | .shl w a b => w ≤ 64 && a.inScope arity && b.inScope arity
  | .narrow w a => w ≤ 64 && a.inScope arity
  | .div a d => a.inScope arity && d < 64
  | .half a => a.inScope arity

def Test.inScope (arity : Nat) : Test → Bool
  | .lit _ => true
  | .flag _ => false
  | .eq a b | .ne a b | .lt a b | .le a b => a.inScope arity && b.inScope arity
  | .fits _ a => a.inScope arity
  | .both a b => a.inScope arity && b.inScope arity

private def bindResult (ρ : Nat → Term) := push ♯0 (fun i => shift 1 (ρ i))

def Post.code (enc : Encoding) (ρ : Nat → Term) : Post → Term
  | .predicate c => lam N (holdsT (c.code enc (bindResult ρ)))
  | .mean => glob 108 ⋆ ρ 0 ⋆ ρ 1

def Post.satisfied (x : Nat → Nat) (r : Nat) : Post → Prop
  | .predicate c => c.eval (fun | 0 => r | i+1 => x i) = true
  | .mean => Mean (x 0) (x 1) r

theorem Post.sub_code (post : Post) :
    sub σ (post.code enc ρ) = post.code enc (fun i => sub σ (ρ i)) := by
  cases post with
  | mean => rfl
  | predicate c =>
    have eq : (fun i => sub (up σ) (bindResult ρ i)) = bindResult (fun i => sub σ (ρ i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change sub (up σ) (shift 1 (ρ i)) = shift 1 (sub σ (ρ i))
        simp only [shift,sub_rename,rename_sub]
        rfl
    simp only [code,holdsT,N,sub,Test.sub_code,eq]

theorem Post.sound {enc : Encoding} (L : Library D) (e : enc.supported D)
    (args : ∀ i, Denotes D (ρ i) (x i)) (post : Post)
    (h : Has D t (post.code enc ρ ⋆ numeral n)) : post.satisfied x n := by
  cases post with
  | mean => exact L.mean h (args 0) (args 1) (.refl _)
  | predicate c =>
    have v : Has D t (holdsT (inst (c.code enc (bindResult ρ)) (numeral n))) :=
      h.cast (.root .beta)
    rw [inst,Test.sub_code] at v
    rw [satisfied]
    apply L.holds_elim v
    apply L.test e
    intro i
    cases i with
    | zero => exact .refl _
    | succ i =>
      change Denotes D (inst (shift 1 (ρ i)) (numeral n)) (x i)
      rw [inst_shift]
      exact args i

structure Contract where
  name : List Nat
  word : Ty
  domain : Test
  defined : Option Test
  post : Post
  witness : Nat × Nat
  compact : Bool := false
  unary : Bool := false

namespace Contract
variable (c : Contract)

def narrow := if c.unary then 0 else c.word.width
def enc := if c.compact then Encoding.compact c.narrow else Encoding.unsigned c.narrow
def validInput (a b : Nat) := a < 2^c.word.width ∧ (if c.unary then b = 0 else b < 2^c.word.width)
def domainAt (a b : Nat) := c.domain.eval (inputs a b)
def postAt (a b n : Nat) := c.post.satisfied (inputs a b) n

def shape (p : Program) :=
  p.name = c.name ∧ c.word ∈ [Ty.u8,.u16,.u32,.u64] ∧
    p.params = (if c.unary then [c.word] else [c.word,c.word]) ∧ p.result = c.word

def inScope : Bool :=
  let n := if c.unary then 1 else 2
  c.witness.1 ≤ 64 && c.witness.2 ≤ 64 && c.domain.inScope n &&
    c.defined.all (·.inScope n) && match c.post with
    | .predicate post => post.inScope (n+1)
    | .mean => !c.unary

instance (p : Program) : Decidable (c.shape p) := by unfold shape; infer_instance
instance (a b : Nat) : Decidable (c.validInput a b) := by unfold validInput; infer_instance

def goal (t : Computation) (ρ : Nat → Term) :=
  (t.check c.defined).claim .contract 202 c.enc ρ (c.domain.code c.enc ρ) (c.post.code c.enc ρ)

def entry (t : Computation) :=
  let fits := glob 55 ⋆ numeral c.word.width
  if c.unary then N ⇒' (fits ⋆ ♯0) ⇒' c.goal t (arguments ♯1 Z)
  else N ⇒' N ⇒' (fits ⋆ ♯1) ⇒' (fits ⋆ ♯1) ⇒' c.goal t (arguments ♯3 ♯2)

def live (t : Computation) :=
  let ρ := arguments (numeral c.witness.1) (numeral c.witness.2)
  (t.check c.defined).live 202 c.enc ρ (c.domain.code c.enc ρ)

def validate (bytes : List Nat) (m : Module) :=
  (linkRun .contract bytes).any fun (p,t) =>
    c.inScope && decide (c.shape p ∧ c.validInput c.witness.1 c.witness.2 ∧
      ((p.owned || p.wide) = true → c.compact = true) ∧
      (c.compact = true → definitionAt m 125 = some doubleBody ∧
        definitionAt m 126 = some oddBody ∧ definitionAt m 127 = some productBody) ∧
      t.extensions m 202 = true) &&
      matchesRoots m (c.entry t) (c.live t)

def Returns (p : Program) (a b : Nat) :=
  ∃ n, Completes p .contract (inputs a b) (.normal n) ∧ c.postAt a b n

def Point (p : Program) (a b : Nat) :=
  (c.domainAt a b = true → c.Returns p a b) ∧
  (c.domainAt a b = false ↔ Completes p .contract (inputs a b) .denied)

structure Adequate (c : Contract) (p : Program) : Prop where
  signature : c.shape p
  point : ∀ a b, c.validInput a b → c.Point p a b
  admitted : c.validInput c.witness.1 c.witness.2 ∧
    c.domainAt c.witness.1 c.witness.2 = true ∧ c.Returns p c.witness.1 c.witness.2

private theorem instance_goal (L : Library D) (h : Has D f (c.entry t))
    (bounds : c.validInput a b) :
    ∃ g, Has D g (c.goal t (arguments (numeral a) (numeral b))) := by
  unfold entry at h
  dsimp only at h
  have fst := L.fits_intro bounds.1
  have fit (n : Nat) : ∀ σ, sub σ (numeral n) = numeral n := numeral_closed n
  have second := bounds.2
  cases u : c.unary <;> simp only [u,Bool.false_eq_true,ite_false,ite_true] at h second
  case true =>
    subst b
    rw [← sub_var (N ⇒' _)] at h
    have root := (h.ap (numeral_has D a)).ap
      (x := con .refl ⋆ B ⋆ lessEq (numeral a) (glob 45 ⋆ numeral c.word.width))
      (by simp only [sub,fit,push]; exact fst)
    simp only [goal,sub,Test.sub_code,Post.sub_code,Computation.sub_claim,arguments_sub,push,Z] at root
    exact ⟨_,root⟩
  rw [← sub_var (N ⇒' _)] at h
  have pair := (h.ap (numeral_has D a)).ap (numeral_has D b)
  have snd := L.fits_intro second
  have arg := pair.ap (x := con .refl ⋆ B ⋆ lessEq (numeral a) (glob 45 ⋆ numeral c.word.width))
    (by simp only [sub,fit,push]; exact fst)
  have root := arg.ap (x := con .refl ⋆ B ⋆ lessEq (numeral b) (glob 45 ⋆ numeral c.word.width))
    (by simp only [sub,fit,push]; exact snd)
  simp only [goal,sub,Test.sub_code,Post.sub_code,Computation.sub_claim,arguments_sub,push] at root
  exact ⟨_,root⟩

theorem sound {t : Computation} (L : Library D) (support : c.enc.supported D)
    (pins : Computation.Pins D 202 t)
    (shape : c.shape p) (bounds : c.validInput c.witness.1 c.witness.2)
    (recovers : Computation.Matches p .contract t)
    (general : Has D f (c.entry t)) (witness : Has D g (c.live t)) : c.Adequate p := by
  have u := Computation.well_formed recovers c.defined
  have checked := pins.check c.defined
  have point (a b : Nat) (valid : c.validInput a b) : c.Point p a b := by
    obtain ⟨_,goalProof⟩ := c.instance_goal L general valid
    have args := arguments_denote D a b
    obtain ⟨post,denied⟩ := Computation.correct (mode := .contract) L checked
      (by nofun) support args u goalProof (L.test support args c.domain)
    have ret (d : c.domainAt a b = true) : c.Returns p a b := by
      obtain ⟨_,normal,_,result⟩ := post d
      exact ⟨_,Computation.normal recovers normal,c.post.sound L support args result⟩
    refine ⟨ret,fun d => Computation.denied recovers (denied rfl d),fun bad => ?_⟩
    cases e : c.domainAt a b with
    | false => rfl
    | true =>
      obtain ⟨_,fin,_⟩ := ret e
      have eq := fin.2.2 _ bad.1
      contradiction
  have args := arguments_denote D c.witness.1 c.witness.2
  have liveProof := Computation.admitted L checked support args u witness (L.test support args c.domain)
  exact ⟨shape,point,bounds,liveProof.1,(point _ _ bounds).1 liveProof.1⟩

/-- From literal BIR bytes, the checked OCS/OCP tables, and an independent
    consumer specification, obtain a total, non-vacuous machine contract. -/
theorem checkModule_adequate (ok : checkModule fuel m ps = true)
    (accept : c.validate bytes m = true) :
    ∃ p, decode bytes = some p ∧ c.Adequate p := by
  obtain ⟨_,E,h⟩ := checkModule_sound _ _ _ ok
  obtain ⟨p,t,a,r,good⟩ := linked_run accept
  obtain ⟨head,roots⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨shape,valid,_,machine,pins⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp head).2
  obtain ⟨l,entryProof,liveProof⟩ := checked_roots h roots
  have support : c.enc.supported (interpretation E) := by
    unfold enc
    split
    · obtain ⟨a,b,c⟩ := machine ‹_›
      exact ⟨by nofun,checked_def h c,l.number (checked_def h a) (checked_def h b)⟩
    · exact ⟨by nofun,.refl,fun _ => .refl _⟩
  exact ⟨p,a,c.sound l support (Computation.pins_of_checked h pins)
    shape valid r entryProof liveProof⟩

/-- If the machine denies the selected admission witness, even a freshly
    checked module with new subject labels cannot validate this envelope. -/
theorem refuse_denied (dec : decode bytes = some p)
    (bad : Executes p .contract (inputs c.witness.1 c.witness.2) .denied)
    (ok : checkModule fuel m ps = true) : c.validate bytes m = false := by
  cases accept : c.validate bytes m with
  | false => rfl
  | true =>
    obtain ⟨q,h,good⟩ := c.checkModule_adequate ok accept
    rw [dec] at h
    cases h
    obtain ⟨_,fin,_⟩ := good.admitted.2.2
    have eq := fin.2.2 _ bad
    contradiction

end Contract
end Oath.BIR
