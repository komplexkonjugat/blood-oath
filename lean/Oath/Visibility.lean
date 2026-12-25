import Oath.Graph

/- Characterize the image of the import map independently of the order
   algorithm. A smaller physical address by itself never grants access. -/
namespace Oath.Graph

inductive Reaches (g : Graph) : Nat → Nat → Prop where
  | direct : g[i]? = some p → d ∈ p.deps → d < i → Reaches g i d
  | via : g[i]? = some p → d ∈ p.deps → d < i → Reaches g d j → Reaches g i j

theorem Reaches.earlier (h : Reaches g i j) : j < i := by
  induction h with
  | direct _ _ lt => exact lt
  | via _ _ lt _ ih => exact Nat.lt_trans ih lt

private theorem grows (g : Graph) (a : List Scope) :
    ∃ r, g.foldl add a = a ++ r ∧ r.length = g.length := by
  induction g generalizing a with
  | nil => exact ⟨[],by simp⟩
  | cons p g ih =>
    obtain ⟨r,h,l⟩ := ih (add a p)
    exact ⟨next a p.deps :: r,by rw [List.foldl_cons,h]; simp [add],by simp [l]⟩

theorem length_history (g : Graph) : (history g).length = g.length := by
  obtain ⟨r,h,l⟩ := grows g []
  simp [history,h,l]

private theorem prior {g : Graph} (hi : i ≤ g.length) (hd : d < i) :
    (history (g.take i))[d]? = (history g)[d]? := by
  obtain ⟨r,h,_⟩ := grows (g.drop i) (history (g.take i))
  have eq : history g = history (g.take i) ++ r := by
    rw [← h]
    unfold history
    rw [← List.foldl_append,List.take_append_drop]
  rw [eq,List.getElem?_append_left (by simp [length_history,hi,hd] : d < (history (g.take i)).length)]

private theorem at_index {g : Graph} (get : g[i]? = some p) :
    (history g)[i]? = some (next (history (g.take i)) p.deps) := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [← prior (Nat.succ_le_of_lt lt) (Nat.lt_succ_self _),List.take_add_one,get]
  have len : (history (g.take i)).length = i := by simp [length_history,Nat.le_of_lt lt]
  change (history (g.take i ++ [p]))[i]? = _
  have eq : history (g.take i ++ [p]) = add (history (g.take i)) p := by
    simp [history]
  rw [eq,add,List.getElem?_append_right (Nat.le_of_eq len),len]
  simp

theorem imports_iff {g : Graph} (hi : i < g.length) :
    j ∈ ((history g)[i]?.getD default).imports ↔ Reaches g i j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have get := List.getElem?_eq_getElem hi
    have len : (history (g.take i)).length = i := by simp [length_history,Nat.le_of_lt hi]
    have dep (d : Nat) :
        j ∈ fromDep (history (g.take i)) d ↔ d < i ∧ (Reaches g d j ∨ j = d) := by
      by_cases lt : d < i
      · have dlt := Nat.lt_trans lt hi
        have h : d < (history g).length := by simpa [length_history] using dlt
        rw [← ih d lt dlt,fromDep,prior (Nat.le_of_lt hi) lt,List.getElem?_eq_getElem h]
        simp [lt]
      · have ge : (history (g.take i)).length ≤ d := by omega
        simp [fromDep,List.getElem?_eq_none ge,lt]
    rw [at_index get]
    simp only [Option.getD_some,next,List.mem_eraseDups,List.mem_flatMap,dep]
    constructor
    · rintro ⟨d,mem,lt,h | rfl⟩
      · exact .via get mem lt h
      · exact .direct get mem lt
    · intro h
      cases h with
      | direct e mem lt =>
        rw [get] at e
        cases e
        exact ⟨_,mem,lt,.inr rfl⟩
      | via e mem lt r =>
        rw [get] at e
        cases e
        exact ⟨_,mem,lt,.inl r⟩

/-- Every imported physical slot comes from a declaration of a reachable
    module, and conversely every such declaration is visible. -/
theorem imported_iff {g : Graph} {b : Block} (get : (layout g)[i]? = some b) :
    (∃ k, k < b.slots.size ∧ b.slot k = address) ↔
      ∃ j, Reaches g i j ∧ start g j ≤ address ∧
        address < start g j + ((g[j]?.map (·.spec.length)).getD 0) := by
  have mem : (∃ k, k < b.slots.size ∧ b.slot k = address) ↔ address ∈ b.slots := by
    rw [Array.mem_iff_getElem]
    exact exists_congr fun k => ⟨fun ⟨lt,e⟩ =>
      ⟨lt,by simpa [Block.slot,lt] using e⟩,fun ⟨lt,e⟩ => ⟨lt,by simp [Block.slot,lt,e]⟩⟩
  rw [mem]
  simp only [layout,List.getElem?_mapIdx] at get
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp get
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  simp only [List.mem_toArray,List.mem_flatMap,imports_iff lt,addresses,List.mem_range'_1]

/-- Give each imported index a symbolic address: the module's index in
    this graph and the declaration's index within that module. -/
def owners (g : Graph) (i : Nat) : List (Nat × Nat) :=
  ((history g)[i]?.getD default).imports.flatMap fun j =>
    (List.range ((g[j]?.map (·.spec.length)).getD 0)).map (j,·)

theorem imported_at {g : Graph} {b : Block} {i k : Nat} (get : (layout g)[i]? = some b)
    (atSlot : (owners g i)[k]? = some (j,n)) : b.slot k = start g j + n := by
  let addr := fun p : Nat × Nat => start g p.1 + p.2
  have eq : b.slots.toList = (owners g i).map addr := by
    simp only [layout,List.getElem?_mapIdx] at get
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp get
    simp only [owners,List.map_flatMap,List.map_map,Function.comp_def,addr]
    congr 1
    funext j
    exact List.range'_eq_map_range
  have h := congrArg (fun l : List Nat => l[k]?) eq
  simp only [Array.getElem?_toList,List.getElem?_map,atSlot] at h
  rw [Block.slot,h]
  rfl

/-- Splitting at a module boundary in the relocated sequence yields the
    original declaration with only its global references translated. -/
theorem statement_at {g : Graph} {b : Block} {i j : Nat} (get : (layout g)[i]? = some b)
    (decl : b.part.spec[j]? = some d) :
    (statements g)[start g i + j]? = some (d.reloc b.slot) := by
  have len : (((layout g).take i).flatMap Block.statements).length = start g i := by
    rw [List.length_flatMap,List.map_take,start,List.map_take]
    congr 2
    apply List.ext_getElem?
    intro k
    simp only [layout,List.getElem?_map,List.getElem?_mapIdx]
    cases g[k]? <;> simp [Block.statements]
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp get
  have cut : layout g = (layout g).take i ++ b :: (layout g).drop (i+1) := by
    rw [← e,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have bound : j < b.statements.length := by
    simpa [Block.statements] using (List.getElem?_eq_some_iff.mp decl).choose
  rw [statements,cut,List.flatMap_append,List.flatMap_cons,
    List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
    List.getElem?_append_left bound,Block.statements,List.getElem?_map,decl]
  rfl

theorem root_reaches {g : Graph} (ok : topology g = true) (h : i < g.length-1) :
    Reaches g (g.length-1) i := by
  have root : g.length-1 < g.length := by omega
  have last : g.length-1 < (history g).length := by simpa [length_history] using root
  have order := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  rw [List.getLast?_eq_getElem?,length_history,List.getElem?_eq_getElem last] at order
  rw [← imports_iff root,List.getElem?_eq_getElem last,Option.getD_some,eq_of_beq order]
  exact List.mem_range.mpr h

private theorem unique (xs acc : List Nat) (h : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    rw [List.eraseDupsBy.loop,List.Nodup,List.pairwise_reverse]
    exact h.imp (fun ne eq => ne eq.symm)
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ h
    · rename_i absent
      apply ih
      refine List.nodup_cons.mpr ⟨?_,h⟩
      intro mem
      have hit : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,mem,by simp⟩
      simp [hit] at absent

private theorem before (g : Graph) (lt : i < j) :
    start g i + ((g[i]?.map (·.spec.length)).getD 0) ≤ start g j := by
  have eq : start g (i+1) = start g i + ((g[i]?.map (·.spec.length)).getD 0) := by
    unfold start
    rw [List.take_add_one,List.map_append,List.sum_append]
    cases g[i]? <;> simp
  rw [← eq]
  obtain ⟨rest,h⟩ := List.take_prefix_take_left (l := g) (show i+1 ≤ j from lt)
  unfold start
  rw [← h,List.map_append,List.sum_append]
  omega

private theorem disjoint (g : Graph) (ne : i ≠ j) (x : Nat) (hx : x ∈ addresses g i)
    (y : Nat) (hy : y ∈ addresses g j) : x ≠ y := by
  rw [addresses,List.mem_range'_1] at hx hy
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := before g lt
    omega
  · have := before g gt
    omega

theorem ready_at {g : Graph} {b : Block} {i : Nat} (get : (layout g)[i]? = some b) :
    b.ready (start g i) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,Array.all_eq_true.mpr ?_⟩
  · simp only [layout,List.getElem?_mapIdx] at get
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp get
    simp
  · intro k lt
    obtain ⟨j,r,_,hi⟩ := (imported_iff get).mp ⟨k,lt,rfl⟩
    simpa [Block.slot,lt] using Nat.lt_of_lt_of_le hi (before g r.earlier)

/-- No two translated indices coincide, including across module
    boundaries or at the start of the local suffix. -/
theorem slot_injective {g : Graph} {b : Block} {i : Nat} (get : (layout g)[i]? = some b)
    (eq : b.slot x = b.slot y) : x = y := by
  have early (k) (lt : k < b.slots.size) : b.slot k < b.base := by
    have base := eq_of_beq (Bool.and_eq_true_iff.mp (ready_at get)).1
    rw [base]
    exact (Block.bounds (ready_at get) 0 k).mpr lt
  have late (k) (le : ¬ k < b.slots.size) : b.slot k = b.base + (k - b.slots.size) := by
    simp [Block.slot,Array.getElem?_eq_none (Nat.le_of_not_lt le)]
  by_cases hx : x < b.slots.size <;> by_cases hy : y < b.slots.size
  · have distinct : b.slots.toList.Nodup := by
      simp only [layout,List.getElem?_mapIdx] at get
      obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp get
      simp only [at_index h,Option.getD_some,next]
      apply List.pairwise_flatMap.mpr
      refine ⟨fun _ _ => List.nodup_range' 1,?_⟩
      exact List.Pairwise.imp (fun ne => disjoint g ne) (unique _ [] (by simp))
    have eq' : b.slots[x] = b.slots[y] := by simpa [Block.slot,hx,hy] using eq
    exact distinct.eq_of_getElem_eq (by simpa using hx) (by simpa using hy) (by simpa using eq')
  · have := early x hx
    rw [late y hy] at eq
    omega
  · have := early y hy
    rw [late x hx] at eq
    omega
  · rw [late x hx,late y hy] at eq
    omega

end Oath.Graph
