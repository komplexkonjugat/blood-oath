import Oath.BIR.Canonical
import Oath.BIR.Symbolic

/- A loop state is a right-nested product, a single component, or zero.
   The environment gives a meaning even to the unused sort of a slot.
   Thus an arbitrary Test or Expr has a total interpretation, while
   reconstruction still refuses a use at the wrong sort. -/
namespace Oath.BIR
open Term

abbrev Bindings := Nat → Term × Term
def emptyBindings : Bindings := fun _ => (Z,F)
def substBindings (σ : Nat → Term) (φ : Bindings) : Bindings :=
  fun i => (sub σ (φ i).1,sub σ (φ i).2)

def Reads (D : Defs) (φ : Bindings) (w : Values) :=
  ∀ i, Denotes D (φ i).1 (w i).1 ∧ Truth D (φ i).2 (w i).2

theorem empty_reads (D) : Reads D emptyBindings emptyValues := fun _ => ⟨.refl _,.refl _⟩

namespace Loop

def sortOf (b : Bool) := if b then B else N

def stateTy : Fields → Term
  | [] => N
  | (_,b)::t => if t.isEmpty then sortOf b else andT (sortOf b) (stateTy t)

def single (b : Bool) (z : Term) := if b then (Z,z) else (z,F)

def bindings : Fields → Term → Bindings
  | [], _ => emptyBindings
  | (i,b)::t, z => fun j =>
    if i = j then single b (if t.isEmpty then z else proj .first (sortOf b) (stateTy t) z)
    else bindings t (proj .second (sortOf b) (stateTy t) z) j

-- Each component is quoted in the same environment. No update
-- changes the interpretation of a subsequent component.
def tuple (emit : Cell → Term) : Transfer → Term
  | [] => Z
  | (_,c)::t => if t.isEmpty then emit c else
      mkPair (sortOf c.isBit) (stateTy (schema t)) (emit c) (tuple emit t)

theorem sub_sort (b : Bool) : sub σ (sortOf b) = sortOf b := by cases b <;> rfl

theorem sub_stateTy (fs : Fields) : sub σ (stateTy fs) = stateTy fs := by
  induction fs with
  | nil => rfl
  | cons field fs ih =>
    obtain ⟨i,b⟩ := field
    rw [stateTy]
    split <;> simp only [andT,sub,sub_sort,ih]

theorem sub_bindings (fs : Fields) (z : Term) :
    substBindings σ (bindings fs z) = bindings fs (sub σ z) := by
  induction fs generalizing z with
  | nil => rfl
  | cons field fs ih =>
    obtain ⟨i,b⟩ := field
    funext j
    have h := congrFun (ih (proj .second (sortOf b) (stateTy fs) z)) j
    simp only [substBindings,proj,sub,sub_sort,sub_stateTy] at h
    simp only [substBindings,bindings]
    split
    · split <;> cases b <;> simp only [single,ite_true,Bool.false_eq_true,ite_false,proj,
        sub,sub_sort,sub_stateTy,Z,F]
    · exact h

theorem sub_tuple (h : ∀ c, sub σ (emit c) = emit' c) (xs : Transfer) :
    sub σ (tuple emit xs) = tuple emit' xs := by
  induction xs with
  | nil => rfl
  | cons field xs ih =>
    obtain ⟨i,c⟩ := field
    rw [tuple,tuple]
    split <;> simp only [mkPair,sub,sub_sort,sub_stateTy,h,ih]

private theorem component {emit : Cell → Term} {c : Cell} (h : Conv D z (emit c))
    (meaning : ∀ a : Cell, Conv D (emit a)
      (if a.isBit then boolean (a.value x w).2 else numeral (a.value x w).1)) :
    Denotes D (single c.isBit z).1 (c.value x w).1 ∧
      Truth D (single c.isBit z).2 (c.value x w).2 := by
  have val := h.trans (meaning c)
  cases c with
  | num => exact ⟨val,.refl _⟩
  | bit => exact ⟨.refl _,val⟩

theorem tuple_reads (meaning : ∀ a : Cell, Conv D (emit a)
    (if a.isBit then boolean (a.value x w).2 else numeral (a.value x w).1))
    (h : Conv D z (tuple emit xs)) :
    Reads D (bindings (schema xs) z) (transfer x w xs) := by
  induction xs generalizing z with
  | nil => exact empty_reads D
  | cons field xs ih =>
    obtain ⟨i,c⟩ := field
    intro j
    cases xs with
    | nil =>
      simp only [schema,List.map_cons,List.map_nil,bindings,transfer,List.isEmpty_nil,ite_true]
      split
      · exact component h meaning
      · exact ⟨.refl _,.refl _⟩
    | cons hd tail =>
      let a := sortOf c.isBit
      let b := stateTy (schema (hd::tail))
      have left : Conv D (proj .first a b z) (emit c) := (Conv.arg _ h).trans (.root .fst)
      have right : Conv D (proj .second a b z) (tuple emit (hd::tail)) :=
        (Conv.arg _ h).trans (.root .snd)
      simp only [schema,List.map_cons,bindings,transfer,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      split
      · exact component left meaning
      · exact ih right j

end Loop
end Oath.BIR
