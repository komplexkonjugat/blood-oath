import Oath.Module
import Oath.Preservation

/- Global renaming is independent of local weakening. In particular there
   is no order assumption on the images of two imported declarations. -/
namespace Oath
open Term

namespace Term

def reloc (f : Nat → Nat) : Term → Term
  | glob i => glob (f i)
  | app a b => app (reloc f a) (reloc f b)
  | pi a b => pi (reloc f a) (reloc f b)
  | lam a b => lam (reloc f a) (reloc f b)
  | t => t

@[simp] theorem reloc_id (t : Term) : reloc id t = t := by
  induction t <;> simp [reloc, *]

theorem reloc_comp (f g : Nat → Nat) (t : Term) : reloc f (reloc g t) = reloc (f ∘ g) t := by
  induction t <;> simp [reloc, *]

theorem reloc_rename (f ρ : Nat → Nat) (t : Term) :
    reloc f (rename ρ t) = rename ρ (reloc f t) := by
  induction t generalizing ρ <;> simp [reloc,rename, *]

theorem reloc_sub (f : Nat → Nat) (σ : Nat → Term) (t : Term) :
    reloc f (sub σ t) = sub (reloc f ∘ σ) (reloc f t) := by
  have lift (s : Nat → Term) : reloc f ∘ up s = up (reloc f ∘ s) := by
    funext i; cases i <;> simp [up,shift,reloc_rename,reloc]
  induction t generalizing σ <;> simp [reloc,sub, *]

theorem reloc_inst (f : Nat → Nat) (b x : Term) :
    reloc f (inst b x) = inst (reloc f b) (reloc f x) := by
  unfold inst
  rw [reloc_sub]
  congr 1
  funext i; cases i <;> rfl

theorem Closed.relocate (c : Closed t) (f : Nat → Nat) : Closed (reloc f t) := by
  -- Instantiate every free local with a constant first. This also handles
  -- closed raw terms for which we have no typing derivation.
  have fixed : sub (fun _ => con .zero) (reloc f t) = reloc f t := by
    simpa only [reloc_sub,Function.comp_def,reloc] using congrArg (reloc f) (c (fun _ => con .zero))
  intro σ
  calc
    sub σ (reloc f t) = sub σ (sub (fun _ => con .zero) (reloc f t)) := congrArg _ fixed.symm
    _ = reloc f t := by rw [sub_comp]; exact fixed

end Term

def Binding.reloc (f : Nat → Nat) (b : Binding) : Binding :=
  ⟨Term.reloc f b.ty, Term.reloc f b.body, b.transparent⟩

/-- Every source binding is found at its translated slot, including its
    transparency flag. Other bindings may occur anywhere in the target. -/
def Embedding (f : Nat → Nat) (E F : Env) :=
  ∀ ⦃i : Nat⦄ ⦃b : Binding⦄, E[i]? = some b → F[f i]? = some (b.reloc f)

variable {f : Nat → Nat} {E F : Env}

theorem Embedding.bound (e : Embedding f E F) {i : Nat} (h : i < E.length) : f i < F.length :=
  (List.getElem?_eq_some_iff.mp (e (List.getElem?_eq_getElem h))).choose

theorem Embedding.widen (e : Embedding f E F) (p : Prefix F G) : Embedding f E G :=
  fun _ _ h => p (e h)

theorem Embedding.extend (e : Embedding f E F) (next : f E.length = F.length) (b : Binding) :
    Embedding f (E ++ [b]) (F ++ [b.reloc f]) := by
  intro i x h
  by_cases lt : i < E.length
  · rw [List.getElem?_append_left lt] at h
    rw [List.getElem?_append_left (e.bound lt)]
    exact e h
  · have bound := (List.getElem?_eq_some_iff.mp h).choose
    simp at bound
    have eq : i = E.length := by omega
    subst i
    simp at h
    simp [next,h]

theorem Embedding.definition (e : Embedding f E F) {i : Nat} (h : i < E.length) :
    defs F (f i) = (defs E i).map (reloc f) := by
  have get := List.getElem?_eq_getElem h
  simp only [defs,e get,get,Option.bind_some,Binding.reloc]
  split <;> rfl

theorem Embedding.opaque (e : Embedding f E F) {i : Nat} {b : Binding}
    (get : E[i]? = some b) (hidden : b.transparent = false) : defs F (f i) = none := by
  simp [defs,e get,Binding.reloc,hidden]

theorem Root.relocate (h : Root a x r) (f : Nat → Nat) :
    Root (reloc f a) (reloc f x) (reloc f r) := by
  cases h <;> simp only [reloc,reloc_inst] <;> constructor

theorem Par.relocate (h : Par (defs E) a b) (e : Embedding f E F) :
    Par (defs F) (reloc f a) (reloc f b) := by
  induction h with
  | @delta i t eq c =>
    have lt : i < E.length := by
      apply Nat.lt_of_not_ge
      intro ng
      simp [defs,List.getElem?_eq_none ng] at eq
    exact .delta (by rw [e.definition lt,eq]; rfl) (c.relocate f)
  | contract r _ _ s i j => exact .contract (r.relocate f) i j (s.relocate f)
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | _ => exact .refl _

theorem Red.relocate (h : Red (defs E) a b) (e : Embedding f E F) :
    Red (defs F) (reloc f a) (reloc f b) :=
  h.map (f := reloc f) (fun s => s.relocate e)

theorem Conv.relocate (h : Conv (defs E) a b) (e : Embedding f E F) :
    Conv (defs F) (reloc f a) (reloc f b) :=
  h.map (f := reloc f) (fun s => s.relocate e)

theorem Lookup.relocate (h : Lookup Γ i A) (f : Nat → Nat) :
    Lookup (Γ.map (reloc f)) i (reloc f A) := by
  induction h with
  | here => rw [shift,reloc_rename]; exact .here
  | there _ ih => rw [shift,reloc_rename]; exact .there ih

theorem signature_reloc (f : Nat → Nat) (c : Prim) : reloc f (signature c) = signature c := by
  cases c <;> rfl

theorem Ty.relocate (h : Ty E Γ t A) (e : Embedding f E F) :
    Ty F (Γ.map (reloc f)) (reloc f t) (reloc f A) := by
  induction h with
  | var l => exact .var (l.relocate f)
  | con => rw [signature_reloc]; exact .con
  | glob get c => exact .glob (e get) (c.relocate f)
  | univ => exact .univ
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => rw [reloc_inst]; exact .app i j
  | conv _ eq i => exact .conv i (eq.relocate e)

theorem Checks.relocate (h : Checks E t A) (e : Embedding f E F) :
    Checks F (reloc f t) (reloc f A) := by
  obtain ⟨⟨i,p⟩,q⟩ := h
  exact ⟨⟨i,p.relocate e⟩,q.relocate e⟩

def Node.reloc (f : Nat → Nat) : Node → Node
  | .glob i => .glob (f i)
  | n => n

def Declaration.reloc (f : Nat → Nat) (d : Declaration) : Declaration :=
  ⟨d.name,d.statement.map (Node.reloc f),d.definition.map (List.map (Node.reloc f))⟩

/-- Equivalence, including failure: a local out-of-range global may not
    become valid by accidentally landing on a checked sibling. -/
theorem expand_reloc (bounds : ∀ i, f i < dst ↔ i < src) (a : Array Term) (n : Node) :
    expand dst (a.map (reloc f)) (n.reloc f) = (expand src a n).map (reloc f) := by
  cases n with
  | var i | univ i | glob i =>
    simp only [expand,Node.reloc,bounds]
    split <;> rfl
  | con => rfl
  | pi i j | lam i j | app i j =>
    simp only [expand,Node.reloc,Array.getElem?_map]
    cases a[i]? <;> cases a[j]? <;> rfl

private def addNode (slots : Nat) (acc : Array Term) (n : Node) := acc.push <$> expand slots acc n

private theorem fold_reloc (bounds : ∀ i, f i < dst ↔ i < src) (a : Array Term) (ns : Terms) :
    (ns.map (Node.reloc f)).foldlM (addNode dst) (a.map (reloc f)) =
    (ns.foldlM (addNode src) a).map (Array.map (reloc f)) := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons,List.foldlM_cons,addNode,expand_reloc bounds]
    cases h : expand src a n with
    | none => rfl
    | some t => simpa [addNode] using ih (a.push t)

theorem table_reloc (bounds : ∀ i, f i < dst ↔ i < src) (ns : Terms) :
    table dst (ns.map (Node.reloc f)) = (table src ns).map (reloc f) := by
  have eq := fold_reloc bounds #[] ns
  simp only [Array.map_empty] at eq
  unfold addNode at eq
  unfold table
  simp only [List.length_map,eq]
  by_cases len : ns.length ≤ 8192
  · cases h : ns.foldlM (fun acc n => acc.push <$> expand src acc n) #[] <;> simp [len,guard]
  · simp only [guard,ite_eq_right len]; rfl

private theorem fold_bound {ns : Terms} {a : Array Term}
    (h : (ns.foldlM (addNode slots) a).isSome = true) (mem : Node.glob i ∈ ns) : i < slots := by
  induction ns generalizing a with
  | nil => contradiction
  | cons n ns ih =>
    rw [List.foldlM_cons] at h
    cases eq : addNode slots a n with
    | none => rw [eq] at h; contradiction
    | some b =>
      rw [eq] at h
      rcases List.mem_cons.mp mem with rfl | tail
      · apply Nat.lt_of_not_ge
        intro ge
        simp [addNode,expand,Nat.not_lt_of_ge ge] at eq
      · exact ih h tail

/-- This holds even for nodes unreachable from the table's last node. -/
theorem table_bound {ns : Terms} (h : (table slots ns).isSome = true) (mem : Node.glob i ∈ ns) :
    i < slots := by
  refine fold_bound (a := #[]) ?_ mem
  unfold table at h
  cases eq : ns.foldlM (addNode slots) #[] with
  | some => rfl
  | none =>
    unfold addNode at eq
    rw [eq] at h
    by_cases len : ns.length ≤ 8192 <;> simp only [guard,len,↓reduceIte] at h <;> contradiction

/-- Success of every table at its own declaration boundary, in a module's
    original numbering. No theorem witness can spill into another module. -/
def LocalTables : Nat → Module → List Terms → Prop
  | _, [], ps => ps = []
  | n, d :: ds, ps =>
    (table n d.statement).isSome = true ∧
    (table n (d.definition.getD (ps.headD []))).isSome = true ∧
    LocalTables (n+1) ds (if d.definition.isSome then ps else ps.tail)

theorem Derives.tables (h : Derives E m ps F) : LocalTables E.length m ps := by
  induction h with
  | done => rfl
  | defn k a b _ _ ih | thm k a b _ _ ih =>
    simp [LocalTables,k,a,b]
    simpa using ih

theorem LocalTables.reflect (bounds : ∀ k i, f i < dst+k ↔ i < src+k)
    (h : LocalTables dst (m.map (Declaration.reloc f)) (ps.map (List.map (Node.reloc f)))) :
    LocalTables src m ps := by
  induction m generalizing src dst ps with
  | nil => simpa [LocalTables] using h
  | cons d ds ih =>
    have now : ∀ i, f i < dst ↔ i < src := bounds 0
    have step (k i : Nat) : f i < dst+1+k ↔ i < src+1+k := by
      simpa only [Nat.add_assoc] using bounds (1+k) i
    have head : (ps.map (List.map (Node.reloc f))).headD [] = (ps.headD []).map (Node.reloc f) := by
      cases ps <;> rfl
    have tail : (ps.map (List.map (Node.reloc f))).tail = ps.tail.map (List.map (Node.reloc f)) := by
      cases ps <;> rfl
    simp only [List.map_cons,LocalTables,Declaration.reloc,head] at h
    cases k : d.definition <;> simp [LocalTables,k,table_reloc now] at h ⊢
    · exact ⟨h.1,h.2.1,ih step (by rw [← tail]; exact h.2.2)⟩
    · exact ⟨h.1,h.2.1,ih step h.2.2⟩

theorem LocalTables.counts (h : LocalTables n m ps) :
    ps.length = (m.filter (·.definition.isNone)).length := by
  induction m generalizing n ps with
  | nil => simp [LocalTables] at h; simp [h]
  | cons d ds ih =>
    cases k : d.definition with
    | some body =>
      simp [LocalTables,k] at h
      simpa [k] using ih h.2.2
    | none =>
      cases ps with
      | nil =>
        rw [LocalTables,k] at h
        exact False.elim (Bool.false_ne_true h.2.1)
      | cons t ts =>
        simp [LocalTables,k] at h
        simp [k,ih h.2.2]

/-- Imported slots may permute. The suffix of new local declarations is
    published in order at the end of the destination prefix. -/
theorem Embedding.bounds (e : Embedding f E F)
    (tail : ∀ k, f (E.length+k) = F.length+k) : ∀ i, f i < F.length ↔ i < E.length := by
  intro i
  refine ⟨fun h => ?_,e.bound⟩
  apply Nat.lt_of_not_ge
  intro ng
  have eq := tail (i-E.length)
  rw [Nat.add_sub_of_le ng] at eq
  omega

theorem Derives.relocate (h : Derives E m ps G) (e : Embedding f E F)
    (tail : ∀ k, f (E.length+k) = F.length+k) :
    ∃ H, Derives F (m.map (Declaration.reloc f)) (ps.map (List.map (Node.reloc f))) H ∧
      Embedding f G H := by
  induction h generalizing F with
  | done => exact ⟨_,.done,e⟩
  | defn k a b c _ ih | thm k a b c _ ih =>
    obtain ⟨H,d,w⟩ := ih (e.extend (tail 0) _) (by
      intro i
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using tail (i+1))
    have bounds := e.bounds tail
    refine ⟨H,?_,w⟩
    simp only [List.map_cons]
    have kind := congrArg (Option.map (List.map (Node.reloc f))) k
    first
    | refine .defn kind ?_ ?_ (c.relocate e) d
    | refine .thm kind ?_ ?_ (c.relocate e) d
    · simp [Declaration.reloc,table_reloc bounds,a]
    · simp [table_reloc bounds,b]

end Oath
