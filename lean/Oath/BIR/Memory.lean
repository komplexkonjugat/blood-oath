import Oath.BIR.Structured

/- The symbolic guard has exactly the success condition of the wire
   operation. The failing case retains the check/proof distinction and
   instruction origin, even for stores whose value is never read. -/
namespace Oath.BIR.Structured

theorem index_sound (n : Nat) (i : Expr) (b : Bounds) (site : Origin)
    (x : Nat → Nat) (w : Values) (next : Move) :
    let m := atIndex n (i.atState x w) b site next
    if (bound n i b).atState x w then m = next
    else m = .stop (.proofGap site) ∨ m = .stop (.trap .bounds site) := by
  cases b with
  | checked | proved =>
    by_cases h : i.atState x w < n <;> simp [atIndex,bound,Test.atState,Expr.atState,h]
  | indexMax m =>
    by_cases a : i.atState x w ≤ m <;> by_cases h : i.atState x w < n <;>
      simp [atIndex,bound,Test.atState,Expr.atState,a,h]

theorem maximum_first (bad : m < i) (n : Nat) (site : Origin) (next : Move) :
    atIndex n i (.indexMax m) site next = .stop (.proofGap site) := by
  simp [atIndex,Nat.not_le.mpr bad]

theorem outside (bad : n ≤ i) (site : Origin) (next : Move) :
    atIndex n i .checked site next = .stop (.trap .bounds site) ∧
    atIndex n i .proved site next = .stop (.proofGap site) ∧
    ∀ m, i ≤ m → atIndex n i (.indexMax m) site next = .stop (.trap .bounds site) := by
  simp [atIndex,Nat.not_lt.mpr bad]

private theorem indexed (h : (bound n i b).atState x w = true) :
    atIndex n (i.atState x w) b site next = next := by
  have e := index_sound n i b site x w next
  exact (ite_eq_left h).mp e

theorem memory_sound (h : memory s op = some (d,v,c)) (a : Agrees x w s f)
    (ok : (c.map (Test.atState x w)).getD true = true) :
    memoryStep (.top f) op = .more (.top (f.write d (v.atState x w))) := by
  cases op with
  | fill =>
    obtain ⟨src,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases src <;> try contradiction
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    simp only [memoryStep,Stack.top,Stack.write,a.read r,Cell.atState,ByteExpr.atState]
  | load =>
    obtain ⟨arr,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases arr <;> try contradiction
    obtain ⟨index,q,h⟩ := Option.bind_eq_some_iff.mp h
    cases index <;> try contradiction
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    simp only [Option.map_some,Option.getD_some] at ok
    simp only [memoryStep,Stack.top,Stack.write,a.read r,a.read q,Cell.atState,Expr.atState,indexed ok]
  | store =>
    obtain ⟨arr,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases arr <;> try contradiction
    obtain ⟨index,q,h⟩ := Option.bind_eq_some_iff.mp h
    cases index <;> try contradiction
    obtain ⟨src,u,h⟩ := Option.bind_eq_some_iff.mp h
    cases src <;> try contradiction
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    simp only [Option.map_some,Option.getD_some] at ok
    simp only [memoryStep,Stack.top,Stack.write,a.read r,a.read q,a.read u,Cell.atState,
      ByteExpr.atState,indexed ok]

end Oath.BIR.Structured
