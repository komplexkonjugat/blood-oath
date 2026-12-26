import Oath.Consistency
import Oath.Module
import Oath.Chunks
import Oath.Visibility
import Oath.BIR.Contract
import Oath.BIR.Equiv
import Oath.BIR.SliceEquiv
import Oath.BIR.SliceCounter

namespace Oath

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
/-- The actual closed signature types are themselves well formed. Use the
    same declaration check as the executable, with ordinary kernel reduction
    for each of the 25 cases. -/
theorem signature_formed (c : Prim) : Checks [] (.con c) (signature c) := by
  have ok : ((declare [] .start (signature c) (.con c)).run 250000).isSome = true := by
    cases c <;> decide +kernel
  obtain ⟨⟨h,_⟩,_⟩ := Option.isSome_iff_exists.mp ok
  exact h.down

theorem checkModule_consistent (fuel : Nat) (m : Module) (proofs : List Terms)
    (ok : checkModule fuel m proofs = true) :
    ∃ E, Derives [] m proofs E ∧ Consistent E := by
  obtain ⟨_,E,h⟩ := checkModule_sound fuel m proofs ok
  exact ⟨E,h,module_consistency (h.valid .start)⟩

theorem Valid.take (v : Valid E) (n : Nat) : Valid (E.take n) := by
  induction v with
  | start => simp; exact .start
  | @extend E b h c ih =>
    by_cases le : n ≤ E.length
    · rw [List.take_append_of_le_length le]
      exact ih
    · rw [List.take_of_length_le (by simp; omega)]
      exact .extend h c

/-- Every checked prefix is consistent. This includes the prefix seen by
    each declaration, even if it mentions earlier opaque theorems. -/
theorem checkModule_prefixes (ok : checkModule fuel m proofs = true) :
    ∃ E, Derives [] m proofs E ∧ ∀ n, Consistent (E.take n) := by
  obtain ⟨_,E,h⟩ := checkModule_sound _ _ _ ok
  exact ⟨E,h,fun n => module_consistency ((h.valid .start).take n)⟩

theorem checkGraph_prefixes (ok : checkGraph fuel g = true) :
    ∃ E, Derives [] (Graph.statements g) (Graph.proofs g) E ∧
      ∀ n, Consistent (E.take n) := by
  obtain ⟨_,_,E,v,d⟩ := checkGraph_sound _ _ ok
  exact ⟨E,d,fun n => module_consistency (v.take n)⟩

/-- At the address of each original declaration the checked environment
    contains its relocated type, the original transparency flag and,
    for a definition, exactly the relocated body. -/
theorem checkGraph_binding (ok : checkGraph fuel g = true) :
    ∃ E, Derives [] (Graph.statements g) (Graph.proofs g) E ∧
      ∀ ⦃i j : Nat⦄ ⦃b : Graph.Block⦄ ⦃d⦄, (Graph.layout g)[i]? = some b →
        b.part.spec[j]? = some d →
        ∃ v, E[Graph.start g i + j]? = some v ∧ v.transparent = d.definition.isSome ∧
          (table (b.slots.size+j) d.statement).map (Term.reloc b.slot) = some v.ty ∧
          ∀ body, d.definition = some body →
            (table (b.slots.size+j) body).map (Term.reloc b.slot) = some v.body := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  refine ⟨E,h,?_⟩
  intro i j b d get decl
  obtain ⟨v,e,flag,ty,body⟩ := h.binding (Graph.statement_at get decl)
  have eq := table_reloc (Graph.Block.bounds (Graph.ready_at get) j)
  simp only [List.length_nil,Nat.zero_add,Declaration.reloc,Option.isSome_map,eq] at e flag ty body
  refine ⟨v,e,flag,ty,?_⟩
  intro t defn
  rw [← eq]
  exact body _ (by rw [defn]; rfl)

/-- Neither kind of checked slot can supply a contradiction, including
    through a type that computes to the contradictory identity. -/
theorem Derives.no_contradiction (h : Derives [] m proofs E) {i : Nat} {b : Binding}
    (get : E[i]? = some b) :
    ¬ Conv (defs E) b.ty contradictionType := by
  intro eq
  have v := h.valid .start
  exact module_consistency v ⟨Term.glob i, (Ty.glob get (v.closed get).1).conv eq⟩

/-- Conversion has no access to the witness used by the consistency model. -/
theorem Red.opaqueSlot {E : Env} {i : Nat} {b : Binding}
    (h : Red (defs E) (.glob i) t) (slot : E[i]? = some b) (hidden : b.transparent = false) :
    t = .glob i := by
  induction h with
  | refl => rfl
  | step _ s ih =>
    subst_vars
    cases s with
    | glob => rfl
    | delta p _ => simp [defs,slot,hidden] at p

theorem checkGraph_opaque (ok : checkGraph fuel g = true) :
    ∃ E, Derives [] (Graph.statements g) (Graph.proofs g) E ∧
      ∀ ⦃i : Nat⦄ ⦃d t⦄, (Graph.statements g)[i]? = some d → d.definition = none →
        Red (defs E) (.glob i) t → t = .glob i := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  refine ⟨E,h,?_⟩
  intro i d t get hidden red
  obtain ⟨b,e,flag⟩ := h.transparency get
  exact red.opaqueSlot (b := b) (by simpa using e) (by simp [flag,hidden])

theorem opaque_ne_rigid {E : Env} {i : Nat} {b : Binding}
    (slot : E[i]? = some b) (hidden : b.transparent = false) (head : tag t = some k) :
    ¬ Conv (defs E) (.glob i) t := by
  rintro ⟨u,left,right⟩
  have h := right.tag head
  rw [left.opaqueSlot slot hidden] at h
  contradiction

end Oath
