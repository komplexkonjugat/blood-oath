import Oath.BIR.Numerals
import Oath.BIR.State
import Oath.BIR.Words

/- Quote the independently reconstructed expression into the checked
   object language. All semantic equations below quantify over substitutions;
   the same reconstruction serves the open entry and the closed witness. -/
namespace Oath.BIR
open Term

inductive Encoding where
  | unsigned (narrow : Nat)
  | compact (narrow : Nat)
  | signed
  deriving DecidableEq

def signedBound := lam N (lessEq ♯0 (glob 45 ⋆ numeral 63))

-- The original unsigned library predates the product slot. Never
-- interpret an unpinned global as multiplication in that environment.
def Encoding.product : Encoding → Term
  | .unsigned _ => productBody
  | _ => glob 127

def Encoding.number : Encoding → Nat → Term
  | .unsigned _ => numeral
  | _ => BIR.compact

theorem Encoding.sub_number (enc : Encoding) (n : Nat) :
    sub σ (enc.number n) = enc.number n := by
  cases enc <;> first | exact sub_numeral n σ | exact sub_compact n

structure Encoding.supported (enc : Encoding) (D : Defs) : Prop where
  bound : enc = .signed → Red D (glob 194) signedBound
  mul : Red D enc.product productBody
  number : ∀ n, Denotes D (enc.number n) n

def Encoding.width (enc : Encoding) (n : Nat) : Term :=
  match enc with
  | .unsigned w | .compact w => if n = w+w then plus (numeral w) (numeral w) else numeral n
  | .signed => numeral n

def Encoding.bound (enc : Encoding) (ty : Ty) (a : Term) :=
  if enc = .signed ∧ ty = .i64 then glob 194 ⋆ a
  else lessEq a (glob 45 ⋆ enc.width ty.bits)

def putTerm (a i v : Term) :=
  lam N (glob 11 ⋆ N ⋆ (glob 37 ⋆ ♯0 ⋆ shift 1 i) ⋆ shift 1 v ⋆ (shift 1 a ⋆ ♯0))

mutual
def Expr.render (enc : Encoding) (ρ : Nat → Term) (φ : Bindings) : Expr → Term
  | .input i => ρ i
  | .field i => (φ i).num
  | .lit n => enc.number n
  | .add a b => plus (a.render enc ρ φ) (b.render enc ρ φ)
  | .sub a b => glob 62 ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ
  | .mul a b => enc.product ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ
  | .half a => glob 52 ⋆ a.render enc ρ φ
  | .narrow w a => Words.narrow (numeral w) (a.render enc ρ φ)
  | .zip op w a b => Words.fold op w ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ
  | .shl w a b => Words.narrow (numeral w) (enc.product ⋆ a.render enc ρ φ ⋆ Words.power (b.render enc ρ φ))
  | .shr a b => glob 78 ⋆ a.render enc ρ φ ⋆ Words.power (b.render enc ρ φ)
  | .div a d => glob 78 ⋆ a.render enc ρ φ ⋆ enc.number (d+1)
  | .rem a d => glob 79 ⋆ a.render enc ρ φ ⋆ d.render enc ρ φ
  | .get a i => a.render enc ρ φ ⋆ i.render enc ρ φ

def ByteExpr.render (enc : Encoding) (ρ : Nat → Term) (φ : Bindings) : ByteExpr → Term
  | .buffer i => (φ i).bytes
  | .fill v => lam N (shift 1 (v.render enc ρ φ))
  | .put a i v => putTerm (a.render enc ρ φ) (i.render enc ρ φ) (v.render enc ρ φ)
end

def Test.render (enc : Encoding) (ρ : Nat → Term) (φ : Bindings) : Test → Term
  | .lit b => boolean b
  | .flag i => (φ i).bit
  | .eq a b => glob 37 ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ
  | .ne a b => glob 82 ⋆ (glob 37 ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ)
  | .le a b => lessEq (a.render enc ρ φ) (b.render enc ρ φ)
  | .lt a b => below (a.render enc ρ φ) (b.render enc ρ φ)
  | .fits t a => enc.bound t (a.render enc ρ φ)
  | .both a b => glob 16 ⋆ a.render enc ρ φ ⋆ b.render enc ρ φ

def Cell.render (enc : Encoding) (ρ : Nat → Term) (φ : Bindings) : Cell → Term
  | .num a => a.render enc ρ φ
  | .bit b => b.render enc ρ φ
  | .bytes _ a => a.render enc ρ φ

def Tree.render (enc : Encoding) (ρ : Nat → Term) (φ : Bindings) (κ : Option Term) : Tree → Term
  | .returned a => glob 95 ⋆ a.render enc ρ φ
  | .resume xs => κ.elim (glob 97) fun k => k ⋆ Loop.tuple (Cell.render enc ρ φ) xs
  | .denied => glob 96
  | .fault => glob 97
  | .guard c t => glob 99 ⋆ c.render enc ρ φ ⋆ t.render enc ρ φ κ
  | .branch c t f => glob 98 ⋆ c.render enc ρ φ ⋆ t.render enc ρ φ κ ⋆ f.render enc ρ φ κ

def Test.code (enc : Encoding) (ρ : Nat → Term) := Test.render enc ρ emptyBindings
def Tree.code (enc : Encoding) (ρ : Nat → Term) := Tree.render enc ρ emptyBindings none

theorem sub_shift_one (σ : Nat → Term) (t : Term) :
    sub (up σ) (shift 1 t) = shift 1 (sub σ t) := by
  simp only [shift,sub_rename,rename_sub]
  rfl

theorem Expr.sub_render (e : Expr) :
    Term.sub σ (e.render enc ρ φ) =
      e.render enc (fun i => Term.sub σ (ρ i)) (substBindings σ φ) := by
  have cl : Term.sub σ enc.product = enc.product := by cases enc <;> rfl
  induction e using Expr.rec (motive_2 := fun a => Term.sub σ (a.render enc ρ φ) =
    a.render enc (fun i => Term.sub σ (ρ i)) (substBindings σ φ))
    <;> simp only [render,ByteExpr.render,plus,putTerm,N,Term.sub,Encoding.sub_number,
      Words.sub_fold,Words.narrow,Words.power,sub_numeral,S,sub_shift_one, *] <;> rfl

theorem ByteExpr.sub_render (a : ByteExpr) :
    sub σ (a.render enc ρ φ) =
      a.render enc (fun i => sub σ (ρ i)) (substBindings σ φ) :=
  (Term.app.inj (Expr.sub_render (σ := σ) (enc := enc) (ρ := ρ) (φ := φ)
    (.get a (.lit 0)))).1

theorem Encoding.sub_width (enc : Encoding) (n : Nat) : sub σ (enc.width n) = enc.width n := by
  cases enc with
  | signed => exact numeral_closed n σ
  | unsigned w | compact w =>
    simp only [width]
    split
    · simp only [plus,sub,sub_numeral]
    · exact numeral_closed n σ

theorem Test.sub_render (c : Test) :
    sub σ (c.render enc ρ φ) = c.render enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  induction c with
  | lit b => cases b <;> rfl
  | flag => rfl
  | fits t a =>
    simp only [render,Encoding.bound]
    split <;> simp only [lessEq,sub,Expr.sub_render,Encoding.sub_width]
  | _ => simp only [render,lessEq,below,sub,Expr.sub_render, *]

theorem Cell.sub_render (c : Cell) :
    sub σ (c.render enc ρ φ) = c.render enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  cases c <;> simp only [render,Test.sub_render,Expr.sub_render,ByteExpr.sub_render]

theorem Tree.sub_render (t : Tree) :
    sub σ (t.render enc ρ φ κ) =
      t.render enc (fun i => sub σ (ρ i)) (substBindings σ φ) (κ.map (sub σ)) := by
  induction t with
  | resume xs =>
    cases κ
    · rfl
    · exact congrArg (Term.app _) (Loop.sub_tuple (fun c => Cell.sub_render c) xs)
  | _ => simp only [render,sub,Expr.sub_render,Test.sub_render, *]

theorem Test.sub_code (c : Test) :
    sub σ (c.code enc ρ) = c.code enc (fun i => sub σ (ρ i)) :=
  c.sub_render (φ := emptyBindings)

theorem Tree.sub_code (t : Tree) :
    sub σ (t.code enc ρ) = t.code enc (fun i => sub σ (ρ i)) :=
  t.sub_render (φ := emptyBindings) (κ := none)

def Result.normal : Result → Bool
  | .returned _ => true
  | _ => false

def Result.excluded : Result → Bool
  | .denied => true
  | _ => false

def Result.value : Result → Nat
  | .returned n => n
  | _ => 0

def Result.pack (r : Result) :=
  flags (boolean r.normal) (boolean r.excluded) (numeral r.value)

def Continuation (D : Defs) (fs : Fields) (κ : Option Term) (k : Values → Result) :=
  match κ with
  | none => ∀ s, k s = Result.fault
  | some t => ∀ z s, Reads D (Loop.bindings fs z) s → Conv D (t ⋆ z) (k s).pack

namespace Library
variable {D : Defs} {enc : Encoding} {r : Result} (L : Library D)
include L

theorem width (enc : Encoding) (n : Nat) : Denotes D (enc.width n) n := by
  cases enc with
  | signed => exact .refl _
  | unsigned w | compact w =>
    simp only [Encoding.width]
    split
    · subst n; exact L.add (.refl _) (.refl _)
    · exact .refl _

theorem bound (e : enc.supported D) (a : Denotes D v n) (ty : Ty) :
    Truth D (enc.bound ty v) (decide (n < 2 ^ ty.bits)) := by
  unfold Encoding.bound
  split
  · rename_i h
    obtain ⟨eq,rfl⟩ := h
    refine (one (e.bound eq) v).conv.trans ?_
    exact L.fits a (bits := 63) (.refl _)
  · exact L.fits a (L.width enc ty.bits)

theorem put_denotes (a : ReadsBytes D t data) (i : Denotes D index atI)
    (v : Denotes D value byte) :
    ReadsBytes D (putTerm t index value) (storeByte data atI byte) := by
  intro j
  have undo (u : Term) : Term.sub (push (numeral j) var) (shift 1 u) = u := inst_shift _ _
  refine (one (Red.refl (a := putTerm t index value)) (numeral j)).conv.trans ?_
  simp only [Term.sub,undo,pushMany,push]
  refine (L.choose N (L.same (m := j) (.refl _) i) _ _).trans ?_
  by_cases same : j = atI
  · subst j
    rw [ite_eq_left (decide_eq_true rfl),load_store_same]
    exact v
  · rw [ite_eq_right (mt of_decide_eq_true same),load_store_other _ _ _ _ same]
    exact a j

theorem expr (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i))
    (s : Reads D φ w) (a : Expr) : Denotes D (a.render enc ρ φ) (a.atState x w) := by
  induction a using Expr.rec (motive_2 := fun t =>
      ReadsBytes D (t.render enc ρ φ) (t.atState x w)) with
  | input i => exact h i
  | field i => exact (s i).num
  | lit n => exact e.number n
  | add _ _ p q => exact L.add p q
  | sub _ _ p q => exact L.sub p q
  | mul _ _ p q => exact L.product e.mul p q
  | half _ p => exact L.half p
  | narrow w _ p => exact Words.narrow_denotes L p w
  | zip op w _ _ p q => exact Words.fold_denotes L op w p q
  | shl w _ _ p q => exact Words.narrow_denotes L (L.product e.mul p (Words.power_denotes L q)) w
  | shr _ _ p q => exact L.quotient p (Words.power_denotes L q) (Nat.two_pow_pos _)
  | div _ d p => exact L.quotient p (e.number (d+1)) (Nat.succ_pos d)
  | rem _ _ p q => exact L.guarded_rem p q
  | get _ _ p q => exact (Conv.arg _ q).trans (p _)
  | buffer i => exact (s i).bytes
  | fill v hv =>
    intro j
    refine (Conv.root .beta).trans ?_
    rw [inst_shift]
    exact hv
  | put _ _ _ ha hi hv => exact L.put_denotes ha hi hv

theorem bytes (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i))
    (s : Reads D φ w) (a : ByteExpr) : ReadsBytes D (a.render enc ρ φ) (a.atState x w) := by
  intro i
  exact (Conv.arg _ (e.number i).symm).trans (L.expr e h s (.get a (.lit i)))

theorem condition (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i))
    (s : Reads D φ w) (c : Test) : Truth D (c.render enc ρ φ) (c.atState x w) := by
  induction c with
  | lit => exact .refl _
  | flag i => exact (s i).bit
  | eq a b => exact L.same (L.expr e h s a) (L.expr e h s b)
  | ne a b => exact L.neg (L.same (L.expr e h s a) (L.expr e h s b))
  | lt a b => exact L.lt (L.expr e h s a) (L.expr e h s b)
  | le a b => exact L.le (L.expr e h s a) (L.expr e h s b)
  | fits t a => exact L.bound e (L.expr e h s a) t
  | both _ _ p q => exact L.both p q

theorem cell (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i)) (s : Reads D φ w)
    (a : Cell) : Loop.Component D x w (a.render enc ρ φ) a := by
  cases a with
  | num v => exact L.expr e h s v
  | bit b => exact L.condition e h s b
  | bytes _ t => exact L.bytes e h s t

theorem test (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i)) (c : Test) :
    Truth D (c.code enc ρ) (c.eval x) := L.condition e h (empty_reads D) c

theorem branch (h : Truth D c b) (t f : Term) :
    Conv D (glob 98 ⋆ c ⋆ t ⋆ f) (if b then t else f) :=
  (three (L .branch) c t f).conv.trans (L.choose (glob 91) h t f)

theorem render (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i))
    (s : Reads D φ w) (next : Continuation D fs κ k)
    (t : Tree) (ok : κ.isSome → t.uniform fs = true) :
    Conv D (t.render enc ρ φ κ) (t.run x w k).pack := by
  induction t with
  | returned a => exact (Conv.arg _ (L.expr e h s a)).trans (one (L .returned) _).conv
  | resume xs =>
    cases κ with
    | none =>
      rw [Tree.run,next _]
      exact (L .fault).conv
    | some t =>
      have shape : schema xs = fs := of_decide_eq_true (ok rfl)
      subst fs
      apply next
      exact Loop.tuple_reads (L.cell e h s) (.refl _)
  | denied => exact (L .denied).conv
  | fault => exact (L .fault).conv
  | guard c t ih =>
    rw [Tree.render,Tree.run]
    refine (two (L .guard) _ _).conv.trans
      ((L.branch (L.condition e h s c) (t.render enc ρ φ κ) (glob 97)).trans ?_)
    cases c.atState x w
    · exact (L .fault).conv
    · exact ih ok
  | branch c t f ih jh =>
    rw [Tree.render,Tree.run]
    refine (L.branch (L.condition e h s c) _ _).trans ?_
    cases c.atState x w
    · exact jh (fun v => (Bool.and_eq_true_iff.mp (ok v)).2)
    · exact ih (fun v => (Bool.and_eq_true_iff.mp (ok v)).1)

theorem tree (e : enc.supported D) (h : ∀ i, Denotes D (ρ i) (x i)) (t : Tree) :
    Conv D (t.code enc ρ) (t.eval x).pack :=
  L.render e h (empty_reads D) (fs := []) (κ := none) (k := fun _ => .fault)
    (fun _ => rfl) t (by nofun)

theorem normal (a : Conv D t r.pack) : Truth D (glob 92 ⋆ t) r.normal :=
  (Conv.arg _ a).trans ((one (L .normal) _).conv.trans (.root .fst))

theorem excluded (a : Conv D t r.pack) : Truth D (glob 93 ⋆ t) r.excluded := by
  have pair : Conv D (proj .second B (andT B N) r.pack)
      (mkPair B N (boolean r.excluded) (numeral r.value)) := .root .snd
  exact (Conv.arg _ a).trans ((one (L .excluded) _).conv.trans
    ((Conv.arg _ pair).trans (.root .fst)))

theorem value (a : Conv D t r.pack) : Denotes D (glob 94 ⋆ t) r.value := by
  have pair : Conv D (proj .second B (andT B N) r.pack)
      (mkPair B N (boolean r.excluded) (numeral r.value)) := .root .snd
  exact (Conv.arg _ a).trans ((one (L .value) _).conv.trans
    ((Conv.arg _ pair).trans (.root .snd)))

end Library
end Oath.BIR
