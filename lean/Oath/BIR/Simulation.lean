import Oath.BIR.Symbolic

namespace Oath.BIR

-- The abstract header forgets dead slots and all registers. A concrete
-- frame may still contain them, but no symbolic read can rely on them.
structure Agrees (x : Nat → Nat) (w : Values) (s : Frame Cell) (f : Frame Value) : Prop where
  block : f.block = s.block
  pc : f.pc = s.pc
  read : ∀ {i c}, s.get i = some c → f.get i = some (c.atState x w)

theorem Agrees.write (h : Agrees x w s f) (d : Loc) (v : Cell) (kill : Option Loc) :
    Agrees x w (s.write d v kill) (f.write d (v.atState x w) kill) := by
  refine ⟨h.block,congrArg Nat.succ h.pc,?_⟩
  intro i c e
  simp only [Frame.write] at e ⊢
  split at e <;> rename_i eq
  · cases e; rw [ite_eq_left eq]
  · rw [ite_eq_right eq]
    split at e
    · contradiction
    · rw [ite_eq_right ‹_›]; exact h.read e

theorem Agrees.goto (h : Agrees x w s f) (j : Nat) : Agrees x w (s.goto j) (f.goto j) :=
  ⟨rfl,rfl,h.read⟩

theorem agrees_start (p : Program) (x : Nat → Nat) :
    Agrees x emptyValues (initial p fun i => .num (.input i)) (initial p fun i => .word (x i)) := by
  refine ⟨rfl,rfl,?_⟩
  intro i c e
  cases i with
  | reg => contradiction
  | slot =>
    simp only [initial] at e ⊢
    split at e
    · cases e; rw [ite_eq_left ‹_›]; rfl
    · contradiction

theorem lit_sound (h : constant t n = some v) : v.atState x w = .word n := by
  unfold constant at h
  split at h
  · split at h <;> cases h <;> rfl
  · cases h; rfl

theorem Tree.choose_run (c : Test) (t f : Tree) (b : Bool) :
    (if b then branch c t f else choose c t f).run x w k =
      if c.atState x w then t.run x w k else f.run x w k := by
  cases b
  case true => rfl
  cases c <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem Tree.check_run (c : Option Test) (t : Tree) :
    (check c t).run x w k =
      if (c.map (Test.atState x w)).getD true then t.run x w k else .fault := by
  cases c <;> rfl

theorem Tree.check_eval (c : Option Test) (t : Tree) :
    (check c t).eval x = if (c.map (Test.eval x)).getD true then t.eval x else .fault := by
  cases c <;> rfl

-- A false guard cannot silently continue. The machine selects the actual
-- trap or gap; the Run encoding needs only the fact that both flags fail.
theorem calculate_sound (h : calculate t a b op = some (v,c))
    (x : Nat → Nat) (w : Values) (inf : Bool) (site : Origin) (k : Value → Move) :
    let m := arithmetic t op inf site (a.atState x w) (b.atState x w) (fun n => k (.word n))
    if (c.map (Test.atState x w)).getD true then m = k (v.atState x w)
    else ∃ o, m = .stop o ∧ o ≠ .stuck ∧ o.observe = .fault := by
  cases op with
  | eq | ne | lt | le | gt | ge | bitAnd | bitOr => cases h; rfl
  | shl | shr =>
    cases h
    simp only [Option.map_some,Option.getD_some,Test.atState,arithmetic,Cell.atState,
      Expr.atState,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    split
    · rename_i h; rw [ite_eq_left (of_decide_eq_true h)]
    · rename_i h; rw [ite_eq_right (fun p => h (decide_eq_true p))]
      cases inf
      · exact ⟨.trap .shiftOutOfBounds site,rfl,by nofun,rfl⟩
      · exact ⟨.proofGap site,rfl,by nofun,rfl⟩
  | sub =>
    cases h
    by_cases signed : t = .i64
    · subst t
      simp only [Option.map_some,Option.getD_some,ite_true,Test.atState,Ty.bits,
        arithmetic,Cell.atState,Expr.atState,Bool.and_eq_true,decide_eq_true_eq]
      split
      · rfl
      · exact ⟨.outsideProfile site,rfl,by nofun,rfl⟩
    · simp only [Option.map_some,Option.getD_some,ite_eq_right signed,Test.atState,
        arithmetic,Cell.atState,Expr.atState]
      split
      · rename_i h; rw [ite_eq_left (of_decide_eq_true h)]
      · rename_i h; rw [ite_eq_right (fun p => h (decide_eq_true p))]
        cases inf
        · exact ⟨.trap .overflow site,rfl,by nofun,rfl⟩
        · exact ⟨.proofGap site,rfl,by nofun,rfl⟩
  | add | mul =>
    cases h
    simp only [Option.map_some,Option.getD_some,Test.atState,
      arithmetic,Cell.atState,Expr.atState]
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
  | rem =>
    rw [calculate] at h
    split at h
    · contradiction
    cases h
    simp only [Option.map_some,Option.getD_some,Test.atState,arithmetic,Cell.atState,Expr.atState]
    split
    · rename_i nz; simp only [ite_eq_right (Nat.ne_of_gt (of_decide_eq_true nz))]
    · rename_i zero; rw [ite_eq_left (Nat.eq_zero_of_not_pos (mt decide_eq_true zero))]
      cases inf
      · exact ⟨.trap .divisionByZero site,rfl,by nofun,rfl⟩
      · exact ⟨.proofGap site,rfl,by nofun,rfl⟩

def Simulates (δ : State → Move) (s : Frame Value) (r : Result) :=
  ∃ o, Finishes δ (.top s) o ∧ o ≠ .stuck ∧ o.observe = r

theorem Simulates.prepend (h : Simulates δ t r) (e : δ (.top s) = .more (.top t)) :
    Simulates δ s r := by
  obtain ⟨o,fin,ok,eq⟩ := h
  exact ⟨o,.more e fin,ok,eq⟩

theorem collected (h : collect s fields = some xs) (a : Agrees x w s f)
    (found : fields.lookup i = some b) :
    f.get (.slot i) = some ((Plan.variable i b).atState x (transfer x w xs)) := by
  induction fields generalizing xs with
  | nil => contradiction
  | cons field fs ih =>
    obtain ⟨j,kind⟩ := field
    rw [collect] at h
    obtain ⟨c,r,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟩,ty,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,rest,e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    by_cases eq : j = i
    · subst j
      rw [List.lookup_cons_self] at found
      cases found
      have t : c.field = b := by
        unfold guard at ty
        split at ty <;> first | assumption | contradiction
      subst b
      rw [a.read r]
      cases c <;> simp [Plan.variable,Cell.field,Cell.atState,Expr.atState,ByteExpr.atState,
        Test.atState,transfer,Cell.value]
    · have neq : (i == j) = false := by simp [Ne.symm eq]
      have r := ih rest (by simpa only [List.lookup_cons,neq] using found)
      rw [r]
      cases b <;> simp [Plan.variable,Cell.atState,Test.atState,Expr.atState,ByteExpr.atState,transfer,eq]

theorem Cut.finish_sound (h : Cut.finish edge s = some t) (a : Agrees x w s f) :
    ∃ xs, t = .resume xs ∧
      Agrees x (transfer x w xs) edge.plan.abstractFrame (f.goto edge.plan.header) := by
  unfold Cut.finish at h
  obtain ⟨⟨⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟩,fixed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs,read,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  refine ⟨xs,rfl,rfl,rfl,?_⟩
  intro i c r
  cases i with
  | reg => contradiction
  | slot i =>
    simp only [Plan.abstractFrame] at r
    split at r
    · cases r
      have ok : edge.plan.captures.all (fun i =>
          decide (s.get (.slot i) = some (.num (.input i)))) = true := by
        unfold guard at fixed
        split at fixed <;> first | assumption | contradiction
      exact a.read (of_decide_eq_true (List.all_eq_true.mp ok i ‹_›))
    · obtain ⟨b,v,rfl⟩ := Option.map_eq_some_iff.mp r
      exact collected (f := f) read a v

-- A cut delegates only a successful continuation. Zero remaining
-- visits signal fault; no real machine transition represents a timeout.
def Resumes (δ : State → Move) (x : Nat → Nat) (cut : Option Cut)
    (k : Values → Result) :=
  ∀ edge, cut = some edge → ∀ w f, Agrees x w edge.plan.abstractFrame f →
    k w ≠ .fault → Simulates δ f (k w)

theorem explore_sound (h : explore p mode cut fuel s = some tree)
    (a : Agrees x w s f) (resume : Resumes (step p mode 0) x cut k)
    (ok : cut.isSome → tree.run x w k ≠ .fault) :
    Simulates (step p mode 0) f (tree.run x w k) := by
  induction fuel generalizing s f tree with
  | zero => contradiction
  | succ fuel ih =>
    rw [explore] at h
    obtain ⟨ins,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
    have atPC : f.fetch p = some ins := by
      simpa only [Frame.fetch,a.pc,a.block] using fetch
    cases ins with
    | tuple | project | call | access | memory => contradiction
    | const d t n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      apply (ih r (a.write _ v none) ok).prepend
      simp only [step,Stack.top,Stack.write,atPC,lit_sound e]
    | copy d src take =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      apply (ih r (a.write d v _) ok).prepend
      simp only [step,Stack.top,Stack.write,atPC,a.read e]
    | extend d src _ _ =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      apply (ih r (a.write _ v none) ok).prepend
      simp only [step,Stack.top,Stack.write,atPC,a.read e]
    | trunc d src _ t =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i u
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
      apply (ih r (a.write _ (.num (.narrow t.width u)) none) ok).prepend
      simp only [step,Stack.top,Stack.write,atPC,a.read e,Cell.atState,Expr.atState]
    | toSigned d src site =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i u
      obtain ⟨body,ebody,q⟩ := Option.bind_eq_some_iff.mp r
      cases q
      simp only [Tree.run,Test.atState,Ty.bits,ite_true,decide_eq_true_eq] at ok ⊢
      split
      · rename_i good
        rw [ite_eq_left good] at ok
        apply (ih ebody (a.write _ (.num u) none) ok).prepend
        simp only [step,Stack.top,Stack.write,atPC,a.read e,Cell.atState,ite_eq_left good]
      · rename_i bad
        refine ⟨.outsideProfile site,.stop ?_,by nofun,rfl⟩
        simp only [step,Stack.top,atPC,a.read e,Cell.atState,ite_eq_right bad]
    | jump j =>
      have move : step p mode 0 (.top f) = .more (.top (f.goto j)) := by
        simp only [step,Stack.top,Stack.goto,atPC]
      apply Simulates.prepend _ move
      cases cut with
      | none => exact ih rest (a.goto j) ok
      | some edge =>
        by_cases eq : j = edge.plan.header
        · subst j
          simp only [ite_true] at rest
          obtain ⟨xs,rfl,ready⟩ := Cut.finish_sound rest a
          exact resume edge rfl _ _ ready (ok rfl)
        · simp only [ite_eq_right eq] at rest
          exact ih rest (a.goto j) ok
    | ret r =>
      obtain ⟨v,e,q⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | bit | bytes => contradiction
      | num v =>
        cases q
        exact ⟨.normal (v.atState x w),
          .stop (by simp only [step,Stack.top,atPC,a.read e,Cell.atState,leave]),by nofun,rfl⟩
    | trap kind i =>
      cases rest
      refine ⟨terminal mode 0 kind i,.stop (by simp only [step,Stack.top,atPC,List.length_nil,Nat.add_zero]),?_,?_⟩ <;>
        unfold terminal <;> split <;> first | rfl | nofun
    | branch i y n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | num | bytes => contradiction
      | bit c =>
        obtain ⟨yes,ey,r⟩ := Option.bind_eq_some_iff.mp r
        obtain ⟨no,en,q⟩ := Option.bind_eq_some_iff.mp r
        cases q
        rw [Tree.choose_run] at ok ⊢
        split at ok
        · rename_i ec
          rw [ite_eq_left ec]
          apply (ih ey (a.goto y) ok).prepend
          simp only [step,Stack.top,atPC,a.read e,Cell.atState,ec]
          rfl
        · rename_i ec
          rw [ite_eq_right ec]
          apply (ih en (a.goto n) ok).prepend
          simp only [step,Stack.top,atPC,a.read e,Cell.atState,Bool.eq_false_iff.mpr ec]
          rfl
    | binary d t op inf i j site =>
      obtain ⟨va,ea,r⟩ := Option.bind_eq_some_iff.mp rest
      cases va with
      | bit | bytes => contradiction
      | num u =>
        obtain ⟨vb,eb,r⟩ := Option.bind_eq_some_iff.mp r
        cases vb with
        | bit | bytes => contradiction
        | num b =>
          obtain ⟨⟨⟩,_,r⟩ := Option.bind_eq_some_iff.mp r
          obtain ⟨⟨v,c⟩,found,r⟩ := Option.bind_eq_some_iff.mp r
          obtain ⟨body,ebody,q⟩ := Option.bind_eq_some_iff.mp r
          cases q
          let next := fun v => Move.more (.top (f.write (.reg d) v))
          have e : step p mode 0 (.top f) =
              arithmetic t op inf site (u.atState x w) (b.atState x w) (fun n => next (.word n)) := by
            simp only [step,Stack.top,Stack.write,atPC,a.read ea,a.read eb,Cell.atState,next]
          have z := calculate_sound found x w inf site next
          rw [Tree.check_run] at ok ⊢
          dsimp only at z
          split
          · rename_i good
            rw [ite_eq_left good] at z ok
            exact (ih ebody (a.write _ v none) ok).prepend (e.trans z)
          · rename_i bad
            rw [ite_eq_right bad] at z
            obtain ⟨o,m,ok,eq⟩ := z
            exact ⟨o,.stop (e.trans m),ok,eq⟩

theorem trace_sound (h : trace p mode fuel s = some tree)
    (a : Agrees x emptyValues s f) : Simulates (step p mode 0) f (tree.eval x) :=
  explore_sound h a (by intro edge; nofun) (by nofun)

theorem reconstruct_sound (h : reconstruct p mode = some tree) (x : Nat → Nat) :
    ∃ o, Executes p mode x o ∧ o ≠ .stuck ∧ o.observe = tree.eval x := by
  obtain ⟨⟨⟩,_,r⟩ := Option.bind_eq_some_iff.mp h
  exact trace_sound r (agrees_start p x)

namespace Loop

theorem recover_sound (h : recover p mode = some body) (x : Nat → Nat) (k : Nat)
    (ok : body.run x k ≠ .fault) :
    ∃ o, Executes p mode x o ∧ o ≠ .stuck ∧ o.observe = body.run x k := by
  unfold recover at h
  obtain ⟨plan,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨initial,pre,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨visit,loop,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟩,_,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  have more (n fromBlock : Nat) :
      Resumes (step p mode 0) x (some ⟨plan,fromBlock⟩) (visits visit x n) := by
    induction n generalizing fromBlock with
    | zero => intro edge e w f a good; exact False.elim (good rfl)
    | succ n ih =>
      intro edge e w f a good
      cases e
      exact explore_sound loop a (ih plan.latch) (fun _ => good)
  exact explore_sound pre (agrees_start p x) (more k plan.preheader) (fun _ => ok)

end Loop

end Oath.BIR
