import Oath.BIR.SliceSymbolic
import Oath.BIR.Simulation

/- Only the success direction is needed. A failed bound, an uncovered
   call or an exhausted visit witness cannot justify a normal outcome.
   The concrete machine retains the distinction between gaps and traps. -/
namespace Oath.BIR.Slice

def Implements (p : Image) (target : Option Nat) (call : Oracle) :=
  ∀ id, target = some id → ∀ i j n, i < 2^32 → j < 2^32 → i < j →
    call i j = .returned n →
      ∃ q, p.leaves.lookup id = some q ∧ BIR.Executes q .contract (args i j) (.normal n)

private theorem num (h : numeric s i = some a) : s.get (.reg i) = some (.num a) := by
  obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp h
  cases v <;> cases r
  exact e

private theorem lift_expr (e : Expr) :
    (Calls.liftExpr e).atState (Calls.extend a b x) w = e.atState x w := by
  induction e <;> simp only [Calls.liftExpr,Expr.atState, *] <;> rfl

private theorem lift_test (c : Test) :
    (Calls.liftTest c).atState (Calls.extend a b x) w = c.atState x w := by
  induction c <;> simp only [Calls.liftTest,Test.atState,lift_expr, *]

private theorem bound (a : Agrees x w s f) (n d : Nat) :
    Agrees (Calls.extend n 0 x) w (bindFrame s d) (f.write (.reg d) (.word n)) := by
  have prev : Agrees (Calls.extend n 0 x) w (Calls.mapFrame liftCell s) f := by
    refine ⟨a.block,a.pc,?_⟩
    intro i c e
    obtain ⟨v,p,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [a.read p]
    cases v <;> simp only [liftCell,Cell.atState,lift_expr,lift_test]
  exact prev.write _ (.num (.input 0)) none

private theorem finish_sound (h : finish edge s offset = some t) (a : Agrees x w s f)
    (outer : ∀ i, x (i+offset) = original i) :
    ∃ ts, t = .resume ts ∧
      Agrees original (transfer x w ts) edge.plan.abstractFrame (f.goto edge.plan.header) := by
  unfold finish at h
  obtain ⟨⟨⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟩,fixed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts,read,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  refine ⟨ts,rfl,rfl,rfl,?_⟩
  intro i c r
  cases i with
  | reg => contradiction
  | slot i =>
    simp only [Plan.abstractFrame] at r
    split at r
    · cases r
      have ok : edge.plan.captures.all (fun j =>
          decide (s.get (.slot j) = some (.num (.input (j+offset))))) = true := by
        unfold guard at fixed
        split at fixed <;> first | assumption | contradiction
      simp only [Frame.goto,a.read (of_decide_eq_true (List.all_eq_true.mp ok i ‹_›)),
        Cell.atState,Expr.atState,outer]
    · obtain ⟨b,v,rfl⟩ := Option.map_eq_some_iff.mp r
      have value := collected (f := f) read a v
      cases b <;> exact value

private theorem access_sound (h : effect target s op = some (d,e)) (a : Agrees x w s f)
    (calls : Implements p target call) (pc : f.fetch p.main = some (.access op))
    (ev : e.eval xs call x w = some n)
    (next : Finishes (step p xs) (.top (f.write (.reg d) (.word n))) o) :
    Finishes (step p xs) (.top f) o := by
  cases op with
  | length =>
    cases h
    cases ev
    exact .more (by simp only [step,Stack.top,pc,access]) next
  | trunc =>
    obtain ⟨_,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases ev
    exact .more (by simp only [step,Stack.top,pc,access,a.read (num r),Cell.atState]) next
  | index _ slot _ b site =>
    obtain ⟨i,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have loaded : load (xs slot) (i.atState x w) b = .word n := by
      apply load_word.mpr
      simp only [Effect.eval] at ev
      split at ev
      · exact ⟨‹_›,ev⟩
      · contradiction
    exact .more (by simp only [step,Stack.top,pc,access,a.read (num r),Cell.atState,loaded]) next
  | call _ j _ _ site =>
    obtain ⟨⟨⟩,slot,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,i,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,k,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hit : target = some j := by
      unfold guard at slot
      split at slot <;> first | assumption | contradiction
    simp only [Effect.eval] at ev
    split at ev <;> try contradiction
    rename_i valid
    split at ev <;> try contradiction
    rename_i result
    cases ev
    obtain ⟨q,found,fin⟩ := calls j hit _ _ _ valid.1 valid.2.1 valid.2.2 result
    refine .more ?_ (return_to_caller (caller := ⟨j,f,d⟩) found fin next)
    simp only [step,Stack.top,pc,access,found,a.read (num i),a.read (num k),Cell.atState]

def Resumes (δ : State → Move) (x : Nat → Nat) (cut : Option Cut) (k : Values → Result) :=
  ∀ edge, cut = some edge → ∀ w f, Agrees x w edge.plan.abstractFrame f →
    ∀ n, k w = .returned n → Finishes δ (.top f) (.normal n)

private theorem check_run (c : Option Test) (body : Path) :
    (Path.check c body).run xs call x w k =
      if (c.map (Test.atState x w)).getD true then body.run xs call x w k else .fault := by
  cases c <;> rfl

theorem walk_sound (h : walk p.main target cut fuel offset s = some path)
    (a : Agrees x w s f) (outer : ∀ i, x (i+offset) = original i)
    (calls : Implements p target call) (resume : Resumes (step p xs) original cut k)
    (ok : path.run xs call x w k = .returned n) :
    Finishes (step p xs) (.top f) (.normal n) := by
  induction fuel generalizing s f path x offset with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at h
    obtain ⟨ins,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
    have pc : f.fetch p.main = some ins := by
      simpa only [Frame.fetch,a.pc,a.block] using fetch
    have lift (z : Nat) : ∀ i, Calls.extend z 0 x (i+(offset+2)) = original i := by
      intro i
      change x (i+offset) = original i
      exact outer i
    cases ins with
    | tuple | project | call => contradiction
    | access op =>
      obtain ⟨⟨d,e⟩,effect,h⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,next,q⟩ := Option.bind_eq_some_iff.mp h
      cases q
      rw [Path.run] at ok
      split at ok
      · contradiction
      · rename_i v ev
        exact access_sound effect a calls pc ev (ih next (bound a v d) (lift _) ok)
    | const d t v =>
      dsimp only at rest
      split at rest
      · obtain ⟨_,next,r⟩ := Option.bind_eq_some_iff.mp rest
        cases r
        exact .more (by simp only [step,Stack.top,pc,BIR.step,Stack.write])
          (ih next (bound a v d) (lift _) ok)
      · obtain ⟨u,e,r⟩ := Option.bind_eq_some_iff.mp rest
        refine .more ?_ (ih r (a.write _ u none) outer ok)
        simp only [step,Stack.top,pc,BIR.step,Stack.write,lit_sound e]
    | copy d src take =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .more ?_ (ih r (a.write d v _) outer ok)
      simp only [step,Stack.top,pc,BIR.step,Stack.write,a.read e]
    | extend =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .more ?_ (ih r (a.write _ v none) outer ok)
      simp only [step,Stack.top,pc,BIR.step,Stack.write,a.read e]
    | jump j =>
      have go : step p xs (.top f) = .more (.top (f.goto j)) := by
        simp only [step,Stack.top,pc,BIR.step,Stack.goto]
      apply Finishes.more go
      cases cut with
      | none => exact ih rest (a.goto j) outer ok
      | some edge =>
        by_cases eq : j = edge.plan.header
        · subst j
          simp only [ite_true] at rest
          obtain ⟨ts,rfl,ready⟩ := finish_sound rest a outer
          exact resume edge rfl _ _ ready n ok
        · simp only [ite_eq_right eq] at rest
          exact ih rest (a.goto j) outer ok
    | ret =>
      obtain ⟨_,e,q⟩ := Option.bind_eq_some_iff.mp rest
      cases q
      cases ok
      exact .stop (by simp only [step,Stack.top,pc,BIR.step,a.read (num e),Cell.atState,leave])
    | trap => cases rest; contradiction
    | branch i y z =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | num => contradiction
      | bit c =>
        obtain ⟨_,ey,r⟩ := Option.bind_eq_some_iff.mp r
        obtain ⟨_,en,q⟩ := Option.bind_eq_some_iff.mp r
        cases q
        rw [Path.run] at ok
        split at ok
        · refine .more ?_ (ih ey (a.goto y) outer ok)
          simp only [step,Stack.top,pc,BIR.step,Stack.goto,a.read e,Cell.atState,‹c.atState x w = true›]
          rfl
        · refine .more ?_ (ih en (a.goto z) outer ok)
          simp only [step,Stack.top,pc,BIR.step,Stack.goto,a.read e,Cell.atState,
            Bool.eq_false_iff.mpr ‹c.atState x w ≠ true›]
          rfl
    | binary d t op inf i j site =>
      obtain ⟨u,ea,r⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨v,eb,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨⟨cell,c⟩,found,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨_,next,q⟩ := Option.bind_eq_some_iff.mp r
      cases q
      rw [check_run] at ok
      split at ok <;> try contradiction
      let out := fun n => Move.more (.top (f.write (.reg d) (.word n)))
      have z := calculate_sound found x w inf site out
      dsimp only at z
      rw [ite_eq_left ‹_›] at z
      refine .more ?_ (ih next (a.write _ cell none) outer ok)
      simp only [step,Stack.top,pc,BIR.step,a.read (num ea),a.read (num eb),Cell.atState]
      exact z

theorem recover_sound (h : recover p.main target = some b) (calls : Implements p target call)
    (ok : b.run xs call x k = .returned n) : Completes p xs x (.normal n) := by
  unfold recover at h
  obtain ⟨init,pre,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨visit,loop,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  apply completes
  refine walk_sound pre (agrees_start _ _) (fun _ => rfl) calls
    (k := visits visit xs call x k) ?_ ok
  unfold recoverVisit at loop
  cases eq : p.main.loop with
  | none => intro edge; nofun
  | some plan =>
    rw [eq] at loop
    suffices ∀ m fromBlock, Resumes (step p xs) x (some ⟨plan,fromBlock⟩)
        (visits visit xs call x m) from this k plan.preheader
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _ bad; contradiction
    | succ m ih =>
      intro fromBlock edge e w f a result good
      cases e
      exact walk_sound loop a (fun _ => rfl) calls (ih plan.latch) good

end Oath.BIR.Slice
