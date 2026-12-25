import Oath.BIR.Symbolic

namespace Oath.BIR

def Frame.realize (s : Frame Cell) (x : Nat → Nat) : Frame Nat :=
  ⟨s.block,s.pc,fun i => (s.get i).map (Cell.eval x)⟩

theorem Frame.realize_write (s : Frame Cell) :
    (s.write d v kill).realize x = (s.realize x).write d (v.eval x) kill := by
  unfold realize write
  congr 1
  funext i
  dsimp only
  split <;> first | rfl | (split <;> rfl)

theorem realize_start (p : Program) (x : Nat → Nat) :
    (start p fun i => .num (.input i)).realize x = start p x := by
  unfold Frame.realize start
  congr 1
  funext i
  cases i with
  | reg => rfl
  | slot => dsimp only; split <;> rfl

private theorem lit_sound (h : constant t n = some v) : v.eval x = n := by
  unfold constant at h
  split at h
  · split at h <;> cases h <;> rfl
  · cases h; rfl

theorem Tree.choose_eval (c : Test) (t f : Tree) :
    (choose c t f).eval x = if c.eval x then t.eval x else f.eval x := by
  cases c <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem Tree.check_eval (c : Option Test) (t : Tree) :
    (check c t).eval x = if (c.map (Test.eval x)).getD true then t.eval x else .fault := by
  cases c <;> rfl

-- A false guard cannot silently continue. The machine selects the actual
-- trap or gap; the Run encoding needs only the fact that both flags fail.
theorem calculate_sound (h : calculate t a b op = some (v,c))
    (x : Nat → Nat) (inf : Bool) (site : Origin) (k : Nat → Move) :
    let m := arithmetic t op inf site (a.eval x) (b.eval x) k
    if (c.map (Test.eval x)).getD true then m = k (v.eval x)
    else ∃ o, m = .stop o ∧ o ≠ .stuck ∧ o.observe = .fault := by
  cases op with
  | eq | lt | le | gt | ge => cases h; rfl
  | add | sub | mul =>
    cases h
    simp only [Option.map_some,Option.getD_some,Test.eval,
      arithmetic,Cell.eval,Expr.eval]
    split
    · rename_i h; rw [ite_eq_left (of_decide_eq_true h)]
    · rename_i h
      rw [ite_eq_right (fun p => h (decide_eq_true p))]
      cases inf
      · exact ⟨.trap .overflow site,rfl,by nofun,rfl⟩
      · exact ⟨.proofGap site,rfl,by nofun,rfl⟩
  | div =>
    cases b <;> try contradiction
    rename_i d
    cases d with
    | zero => contradiction
    | succ d =>
      simp only [calculate] at h
      split at h
      · rename_i e; cases h; rw [e.2]; rfl
      · cases h; rfl

def Simulates (δ : Frame Nat → Move) (s : Frame Nat) (r : Result) :=
  ∃ o, Finishes δ s o ∧ o ≠ .stuck ∧ o.observe = r

private theorem Simulates.prepend (h : Simulates δ t r) (e : δ s = .more t) :
    Simulates δ s r := by
  obtain ⟨o,fin,ok,eq⟩ := h
  exact ⟨o,.more e fin,ok,eq⟩

private theorem Simulates.write {s : Frame Cell} (x : Nat → Nat) (d : Loc) (v : Cell) (kill : Option Loc)
    (h : Simulates δ ((s.write d v kill).realize x) r)
    (e : δ (s.realize x) = .more ((s.realize x).write d (v.eval x) kill)) :
    Simulates δ (s.realize x) r := by
  rw [Frame.realize_write] at h
  exact h.prepend e

theorem trace_sound (h : trace p mode fuel s = some tree) (x : Nat → Nat) :
    Simulates (step p mode 0) (s.realize x) (tree.eval x) := by
  induction fuel generalizing s tree with
  | zero => contradiction
  | succ fuel ih =>
    rw [trace] at h
    obtain ⟨ins,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
    have f : (s.realize x).fetch p = some ins := fetch
    have get (i : Loc) : (s.realize x).get i = (s.get i).map (Cell.eval x) := rfl
    cases ins with
    | const d t n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      apply Simulates.write x (.reg d) v none (ih r)
      simp only [step,f,lit_sound e]
    | copy d src take =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      apply Simulates.write x d v (if take then some src else none) (ih r)
      simp only [step,f,get,e,Option.map_some]
    | extend d src _ _ =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      apply Simulates.write x (.reg d) v none (ih r)
      simp only [step,f,get,e,Option.map_some]
    | jump j =>
      apply (ih (s := s.goto j) rest).prepend
      rw [step,f]
      rfl
    | ret r =>
      obtain ⟨v,e,q⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | bit => contradiction
      | num a =>
        cases q
        exact ⟨.normal (a.eval x),.stop (by simp only [step,f,get,e,Option.map_some,Cell.eval]),by nofun,rfl⟩
    | trap k i =>
      cases rest
      refine ⟨terminal mode 0 k i,.stop (by rw [step,f]),?_,?_⟩ <;>
        unfold terminal <;> split <;> first | rfl | nofun
    | branch i y n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | num => contradiction
      | bit c =>
        obtain ⟨yes,ey,r⟩ := Option.bind_eq_some_iff.mp r
        obtain ⟨no,en,q⟩ := Option.bind_eq_some_iff.mp r
        cases q
        rw [Tree.choose_eval]
        cases ec : c.eval x
        · apply (ih en).prepend
          simp only [step,f,get,e,Option.map_some,Cell.eval,ec]
          rfl
        · apply (ih ey).prepend
          simp only [step,f,get,e,Option.map_some,Cell.eval,ec]
          rfl
    | binary d t op inf i j site =>
      obtain ⟨va,ea,r⟩ := Option.bind_eq_some_iff.mp rest
      cases va with
      | bit => contradiction
      | num a =>
        obtain ⟨vb,eb,r⟩ := Option.bind_eq_some_iff.mp r
        cases vb with
        | bit => contradiction
        | num b =>
          obtain ⟨⟨⟩,_,r⟩ := Option.bind_eq_some_iff.mp r
          obtain ⟨⟨v,c⟩,found,r⟩ := Option.bind_eq_some_iff.mp r
          obtain ⟨body,ebody,q⟩ := Option.bind_eq_some_iff.mp r
          cases q
          let k := fun n => Move.more ((s.realize x).write (.reg d) n)
          have e : step p mode 0 (s.realize x) =
              arithmetic t op inf site (a.eval x) (b.eval x) k := by
            simp only [step,f,get,ea,eb,Option.map_some,Cell.eval,k]
          have z := calculate_sound found x inf site k
          rw [Tree.check_eval]
          dsimp only at z
          split
          · rename_i ok
            rw [ite_eq_left ok] at z
            exact Simulates.write x (.reg d) v none (ih ebody) (e.trans z)
          · rename_i bad
            rw [ite_eq_right bad] at z
            obtain ⟨o,m,ok,eq⟩ := z
            exact ⟨o,.stop (e.trans m),ok,eq⟩

theorem reconstruct_sound (h : reconstruct p mode = some tree) (x : Nat → Nat) :
    ∃ o, Executes p mode x o ∧ o ≠ .stuck ∧ o.observe = tree.eval x := by
  have s := trace_sound h x
  rw [realize_start] at s
  exact s

end Oath.BIR
