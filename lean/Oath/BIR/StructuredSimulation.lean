import Oath.BIR.Memory
import Oath.BIR.Adequacy

/- The machine has no loop stack or fuel. The induction hypothesis for
   each in-scope continuation is an ordinary finite machine execution
   from *any* concrete frame agreeing with that header's abstraction. -/
namespace Oath.BIR.Structured

def Resumes (δ : State → Move) (x : Nat → Nat) (env : Env Resume) :=
  ∀ key w f, Agrees x w key.1.abstractFrame f →
    env key w ≠ .fault → Simulates δ f (env key w)

theorem Resumes.install_step (h : Resumes δ x env) (key : Key) (body : Resume → Resume)
    (step : ∀ more, Resumes δ x (install env key more) →
      ∀ w f, Agrees x w key.1.abstractFrame f → body more w ≠ .fault → Simulates δ f (body more w))
    (n : Nat) :
    ∀ w f, Agrees x w key.1.abstractFrame f →
      iterate body n w ≠ .fault → Simulates δ f (iterate body n w) := by
  induction n with
  | zero => intro w f _ bad; exact False.elim (bad rfl)
  | succ n ih =>
    apply step
    intro next w f a
    unfold install
    split
    · subst next; exact ih w f a
    · exact h next w f a

private theorem cut_sound (h : cut plan s = some xs) (a : Agrees x w s f) :
    Agrees x (transfer x w xs) plan.abstractFrame (f.goto plan.header) := by
  unfold cut at h
  obtain ⟨t,found,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ys,rfl,ready⟩ := Cut.finish_sound found a
  cases e
  exact ready

theorem walk_sound (h : walk p mode n s = some t) (a : Agrees x w s f)
    (r : Resumes (step p mode 0) x env) (ok : t.eval x fuel w env ≠ .fault) :
    Simulates (step p mode 0) f (t.eval x fuel w env) := by
  induction n generalizing t s w f env with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at h
    obtain ⟨ins,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
    have pc : f.fetch p = some ins := by
      simpa only [Frame.fetch,a.pc,a.block] using fetch
    cases ins with
    | tuple | project | call | access => contradiction
    | memory op =>
      obtain ⟨⟨d,v,c⟩,e,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨body,ebody,last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      rw [Path.check_eval] at ok ⊢
      split at ok
      · rename_i good
        rw [ite_eq_left good]
        apply (ih ebody (a.write _ v none) r ok).prepend
        simp only [step,Stack.top,pc]
        exact memory_sound e a good
      · contradiction
    | const d ty v =>
      obtain ⟨c,e,body⟩ := Option.bind_eq_some_iff.mp rest
      apply (ih body (a.write _ c none) r ok).prepend
      simp only [step,Stack.top,Stack.write,pc,lit_sound e]
    | copy d src take =>
      obtain ⟨c,e,body⟩ := Option.bind_eq_some_iff.mp rest
      apply (ih body (a.write d c _) r ok).prepend
      simp only [step,Stack.top,Stack.write,pc,a.read e]
    | extend d src _ _ =>
      obtain ⟨c,e,body⟩ := Option.bind_eq_some_iff.mp rest
      apply (ih body (a.write _ c none) r ok).prepend
      simp only [step,Stack.top,Stack.write,pc,a.read e]
    | trunc d src _ t =>
      obtain ⟨v,e,tail⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i u
      obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp tail
      apply (ih body (a.write _ (.num (.narrow t.width u)) none) r ok).prepend
      simp only [step,Stack.top,Stack.write,pc,a.read e,Cell.atState,Expr.atState]
    | toSigned d src site =>
      obtain ⟨v,e,tail⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i u
      obtain ⟨_,body,q⟩ := Option.bind_eq_some_iff.mp tail
      cases q
      simp only [Path.eval,Test.atState,Ty.bits,ite_true,decide_eq_true_eq] at ok ⊢
      split at ok
      · rename_i good
        rw [ite_eq_left good]
        apply (ih body (a.write _ (.num u) none) r ok).prepend
        simp only [step,Stack.top,Stack.write,pc,a.read e,Cell.atState,ite_eq_left good]
      · contradiction
    | jump j =>
      have jump : step p mode 0 (.top f) = .more (.top (f.goto j)) := by
        simp only [step,Stack.top,Stack.goto,pc]
      apply Simulates.prepend _ jump
      dsimp only at rest
      split at rest
      · exact ih rest (a.goto j) r ok
      · rename_i q found
        have same := List.find?_some found
        have target : q.header = j := eq_of_beq same
        subst j
        obtain ⟨xs,read,tail⟩ := Option.bind_eq_some_iff.mp rest
        have ready := cut_sound read a
        split at tail
        · obtain ⟨body,e,last⟩ := Option.bind_eq_some_iff.mp tail
          cases last
          exact r.install_step (q,schema xs)
            (fun more v => body.eval x fuel v (install env (q,schema xs) more))
            (fun _ resume _ _ agree good => ih e agree resume good) fuel _ _ ready ok
        · obtain ⟨⟨⟩,_,last⟩ := Option.bind_eq_some_iff.mp tail
          cases last
          exact r (q,schema xs) _ _ ready ok
    | ret i =>
      obtain ⟨v,e,last⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | bit | bytes => contradiction
      | num v =>
        cases last
        exact ⟨.normal (v.atState x w),
          .stop (by simp only [step,Stack.top,pc,a.read e,Cell.atState,leave]),by nofun,rfl⟩
    | trap kind site =>
      cases rest
      refine ⟨terminal mode 0 kind site,.stop (by simp only [step,Stack.top,pc,List.length_nil,Nat.add_zero]),?_,?_⟩
      · unfold terminal; split <;> nofun
      · unfold terminal; split <;> rfl
    | branch i y z =>
      obtain ⟨v,e,tail⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | num | bytes => contradiction
      | bit c =>
        obtain ⟨yes,ey,tail⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨no,en,last⟩ := Option.bind_eq_some_iff.mp tail
        cases last
        rw [Path.eval] at ok ⊢
        split at ok
        · rename_i ec; rw [ite_eq_left ec]
          apply (ih ey (a.goto y) r ok).prepend
          simp only [step,Stack.top,pc,a.read e,Cell.atState,ec]
          rfl
        · rename_i ec; rw [ite_eq_right ec]
          apply (ih en (a.goto z) r ok).prepend
          simp only [step,Stack.top,pc,a.read e,Cell.atState,Bool.eq_false_iff.mpr ec]
          rfl
    | binary d ty op inf i j site =>
      obtain ⟨va,ea,tail⟩ := Option.bind_eq_some_iff.mp rest
      cases va with
      | bit | bytes => contradiction
      | num u =>
        obtain ⟨vb,eb,tail⟩ := Option.bind_eq_some_iff.mp tail
        cases vb with
        | bit | bytes => contradiction
        | num b =>
          obtain ⟨⟨⟩,_,tail⟩ := Option.bind_eq_some_iff.mp tail
          obtain ⟨⟨v,c⟩,found,tail⟩ := Option.bind_eq_some_iff.mp tail
          obtain ⟨body,ebody,last⟩ := Option.bind_eq_some_iff.mp tail
          cases last
          let next := fun z => Move.more (.top (f.write (.reg d) z))
          have e : step p mode 0 (.top f) =
              arithmetic ty op inf site (u.atState x w) (b.atState x w) (fun n => next (.word n)) := by
            simp only [step,Stack.top,Stack.write,pc,a.read ea,a.read eb,Cell.atState,next]
          have z := calculate_sound found x w inf site next
          rw [Path.check_eval] at ok ⊢
          dsimp only at z
          split at ok
          · rename_i good
            rw [ite_eq_left good] at z ⊢
            exact (ih ebody (a.write _ v none) r ok).prepend (e.trans z)
          · contradiction

theorem executes (recovers : recover p mode = some t)
    (ok : (t.check c).run x k ≠ .fault) :
    ∃ o, Completes p mode x o ∧ o.observe = (t.check c).run x k := by
  unfold Path.run at ok ⊢
  rw [Path.check_eval] at ok ⊢
  split at ok
  · rw [ite_eq_left ‹_›]
    obtain ⟨o,fin,_,eq⟩ := walk_sound recovers (agrees_start p x)
      (fun _ _ _ _ h => False.elim (h rfl)) ok
    exact ⟨o,completes fin,eq⟩
  · contradiction

theorem normal_execution (r : recover p mode = some t)
    (ok : ((t.check c).run x k).normal = true) :
    Completes p mode x (.normal ((t.check c).run x k).value) := by
  obtain ⟨o,fin,eq⟩ := executes (c := c) (x := x) (k := k) r
    (by intro bad; rw [bad] at ok; contradiction)
  rw [← eq] at ok ⊢
  cases o <;> first | contradiction | exact fin

theorem denied_execution (r : recover p .contract = some t)
    (ok : ((t.check c).run x 0).excluded = true) : Completes p .contract x .denied := by
  obtain ⟨o,fin,eq⟩ := executes (c := c) (x := x) (k := 0) r
    (by intro bad; rw [bad] at ok; contradiction)
  rw [← eq] at ok
  cases o <;> first | contradiction | exact fin

end Oath.BIR.Structured
