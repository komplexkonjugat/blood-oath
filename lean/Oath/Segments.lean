import Oath.Module

/- A large kernel reduction can retain all intermediate terms at once.
   Prove the same check in segments, threading the exact remaining fuel,
   declarations and witnesses. The lemmas also apply inside each relocated
   graph segment. They supply no additional input to the executable. -/
namespace Oath.Segments

def remaining {E : Env} (v : Valid E) (m : Module) (ps : List Terms) (gas : Nat) :=
  ((checkDecls E v m ps).run gas).map Prod.snd

-- Reconstruct the syntactic environment without evaluating past proofs
-- repeatedly. The defaults for malformed tables are unreachable by `result`.
def extend (E : Env) : Module → List Terms → Env
  | [], _ => E
  | d :: ds, ps =>
    let ty := (table E.length d.statement).getD (.univ 0)
    let t := (table E.length (d.definition.getD (ps.headD []))).getD (.univ 0)
    extend (E ++ [⟨ty,t,d.definition.isSome⟩]) ds (if d.definition.isSome then ps else ps.tail)

theorem result (h : Derives E m ps F) : extend E m ps = F := by
  induction h with
  | done => rfl
  | defn k a b _ _ ih | thm k a b _ _ ih => simp [extend,k,a,b,ih]

theorem append (a : Derives E m ps F) (b : Derives F n qs G) :
    Derives E (m ++ n) (ps ++ qs) G := by
  induction a with
  | done => exact b
  | defn k t p c _ ih => exact .defn k t p c (ih b)
  | thm k t p c _ ih => exact .thm k t p c (ih b)

theorem validAfter {E : Env} {v : Valid E} (h : remaining v m ps f = some k) :
    Valid (extend E m ps) := by
  obtain ⟨⟨⟨F,d⟩,_⟩,_,_⟩ := Option.map_eq_some_iff.mp h
  rw [result d]
  exact d.valid v

private theorem discard (o : Option (α × Nat)) (p : α × Nat → β) :
    (o.bind (fun x => pure (p x,x.2))).map Prod.snd = o.map Prod.snd := by
  cases o <;> rfl

/-- Cancel or prepend an actual run of the checker. The continuation
    uses exactly its output environment and remaining fuel. -/
theorem resume {E : Env} {v : Valid E} {m n : Module} {ps qs : List Terms} {f k l : Nat}
    (h : remaining v m ps f = some k) :
    remaining v (m ++ n) (ps ++ qs) f = some l ↔
      ∀ w : Valid (extend E m ps), remaining w n qs k = some l := by
  induction m generalizing ps f E with
  | nil =>
    cases ps with
    | nil =>
      have e : f = k := Option.some.inj h
      subst f
      exact ⟨fun g _ => g,fun g => g v⟩
    | cons => contradiction
  | cons d ds ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      have step : StateT.run tick (f+1) = some ((),f) := rfl
      simp only [remaining,checkDecls,StateT.run_bind,step,Option.bind_eq_bind,Option.bind_some] at h
      conv =>
        lhs
        simp only [remaining,checkDecls,List.cons_append,StateT.run_bind,
          step,Option.bind_eq_bind,Option.bind_some]
      split at h
      · contradiction
      split at h
      · -- A definition consumes no witness.
        split at h
        · contradiction
        rename_i A s body b t p
        have ext : extend E (d::ds) ps = extend (E ++ [⟨A,t,true⟩]) ds ps := by
          simp [extend,s,b,p]
        rw [ext]
        simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind] at h ⊢
        cases eq : (declare E v A t).run f with
        | none => rw [eq] at h; contradiction
        | some res =>
          simp only [eq,Option.bind_some,discard] at h ⊢
          exact ih h
      · -- A theorem needs the next witness from the first segment.
        cases ps with
        | nil => contradiction
        | cons proof rest =>
          simp only [List.cons_append] at h ⊢
          split at h
          · contradiction
          rename_i A s b t p
          have ext : extend E (d::ds) (proof::rest) = extend (E ++ [⟨A,t,false⟩]) ds rest := by
            simp [extend,s,b,p]
          rw [ext]
          simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind] at h ⊢
          cases eq : (declare E v A t).run f with
          | none => rw [eq] at h; contradiction
          | some res =>
            simp only [eq,Option.bind_some,discard] at h ⊢
            exact ih h

theorem chain {E : Env} {v : Valid E} {m n : Module} {ps qs : List Terms} {f k l : Nat}
    (h : remaining v m ps f = some k) (g : remaining (validAfter h) n qs k = some l) :
    remaining v (m ++ n) (ps ++ qs) f = some l := (resume h).mpr (fun _ => g)

theorem derivesAfter {E : Env} {v : Valid E} (h : remaining v m ps f = some k) :
    Derives E m ps (extend E m ps) := by
  obtain ⟨⟨⟨F,d⟩,_⟩,_,_⟩ := Option.map_eq_some_iff.mp h
  rw [result d]
  exact d

/-- Split a single theorem at the boundary between table expansion and
    checking. Both expansions must agree exactly with the supplied terms.
    Charge the declaration tick and run the unchanged `declare`. -/
theorem theoremStep {E : Env} (v : Valid E) {d : Declaration} (defn : d.definition = none)
    (s : table E.length d.statement = some A) (p : table E.length proof = some t)
    (ok : ((declare E v A t).run f).map Prod.snd = some z) :
    remaining v [d] [proof] (f+1) = some z := by
  obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [remaining,checkDecls,StateT.run_bind,
    show StateT.run tick (f+1) = some ((),f) from rfl,Option.bind_eq_bind,Option.bind_some]
  split <;> rename_i eq
  · rw [s] at eq; contradiction
  rw [s] at eq; cases eq
  split <;> rename_i flag
  · rw [defn] at flag; contradiction
  split <;> rename_i body
  · rw [p] at body; contradiction
  rw [p] at body; cases body
  simp only [StateT.run_bind,Option.bind_eq_bind,h,Option.bind_some]
  rfl

/-- Check aggregate bounds on the whole input, including label uniqueness
    across segment boundaries. -/
theorem closeModule {m : Module} {ps : List Terms} {f k : Nat}
    (h : remaining .start m ps f = some k) (b : bounded m ps = true) :
    checkModule f m ps = true := by
  obtain ⟨x,ok,_⟩ := Option.map_eq_some_iff.mp h
  simp [checkModule,b,ok]

end Oath.Segments
