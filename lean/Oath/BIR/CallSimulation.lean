import Oath.BIR.Calls
import Oath.BIR.Simulation

/- A symbolic region runs above an arbitrary concrete caller stack. If
   the continuation after its return finishes, so does the region. This
   form composes two sibling calls without splitting a step allowance. -/
namespace Oath.BIR.Calls

def value (pair : Bool) (a b : Nat) : Value :=
  if pair then .pair a b else .word a

def eval (x : Nat → Nat) : Atom → Value
  | .num a => .word (a.atState x emptyValues)
  | .bit b => .word (b.eval x).toNat
  | .pair a b => .pair (a.atState x emptyValues) (b.atState x emptyValues)
  | .bytes n a => .bytes n (a.atState x emptyValues)

theorem eval_cell (x : Nat → Nat) (c : Cell) :
    eval x (ofCell c) = c.atState x emptyValues := by cases c <;> rfl

private theorem lift_test (c : Test) :
    (liftTest c).atState (extend a b x) emptyValues = c.atState x emptyValues := by
  induction c <;> simp only [liftTest,Test.atState,lift_expr, *]

private theorem lift_atom (v : Atom) :
    eval (extend a b x) (liftAtom v) = eval x v := by
  cases v <;> simp only [liftAtom,eval,Test.eval,lift_expr,lift_bytes,lift_test]

private theorem lift_frame (f : Frame Atom) :
    mapFrame (eval (extend a b x)) (mapFrame liftAtom f) = mapFrame (eval x) f := by
  have eq : eval (extend a b x) ∘ liftAtom = eval x := funext lift_atom
  simp only [mapFrame,Option.map_map,eq]

def realize (x : Nat → Nat) (tail : List (Saved Value)) (s : Stack Atom) : State :=
  ⟨s.id,mapFrame (eval x) s.frame,s.saved.map (mapSaved (eval x)) ++ tail⟩

private theorem lift_stack (s : Stack Atom) :
    realize (extend a b x) tail (mapStack liftAtom s) = realize x tail s := by
  have eq : mapSaved (eval (extend a b x)) ∘ mapSaved liftAtom = mapSaved (eval x) := by
    funext f
    simp only [Function.comp_apply,mapSaved,lift_frame]
  simp only [realize,mapStack,lift_frame,List.map_map,eq]

private theorem map_write (g : α → β) (f : Frame α) (d : Loc) (v : α) (kill : Option Loc) :
    mapFrame g (f.write d v kill) = (mapFrame g f).write d (g v) kill := by
  simp only [mapFrame,Frame.write]
  congr 1
  funext i
  split <;> first | rfl | (split <;> rfl)

private theorem write (s : Stack Atom) (d : Loc) (v : Atom) (kill : Option Loc) :
    realize x tail (s.write d v kill) = (realize x tail s).write d (eval x v) kill := by
  simp only [realize,Stack.write,map_write]

private theorem enter (s : Stack Atom) (d j : Nat) (v : Atom) :
    realize x tail (s.enter d j v) = (realize x tail s).enter d j (eval x v) := by
  have eq : mapFrame (eval x) (argument v) = argument (eval x v) := by
    simp only [mapFrame,argument]
    congr 1
    funext l
    cases l with
    | reg => rfl
    | slot i => cases i <;> rfl
  simp only [realize,Stack.enter,List.map_cons,List.cons_append,mapSaved,eq]

private theorem resume (f : Saved Atom) (rest : List (Saved Atom)) (v : Atom) :
    realize x tail (f.resume rest v) =
      (mapSaved (eval x) f).resume (rest.map (mapSaved (eval x)) ++ tail) (eval x v) := by
  simp only [realize,Saved.resume,mapSaved,map_write]

private theorem bind (s : Stack Atom) (d : Nat) (pair : Bool) (a b : Nat) :
    realize (extend a (if pair then b else 0) x) tail (bindResult pair s d) =
      (realize x tail s).write (.reg d) (value pair a b) := by
  rw [bindResult,write,lift_stack]
  cases pair <;> rfl

private theorem read (h : s.get i = some v) :
    (mapFrame (eval x) s).get i = some (eval x v) := by simp only [mapFrame,h,Option.map_some]

-- A fault (including recursion exhaustion) has no successful
-- continuation. Only an entry denial can finish without a value.
def After (δ : State → Move) (tail : List (Saved Value)) (pair : Bool)
    (o : Outcome) : Answer → Prop
  | .ok a b =>
    match tail with
    | [] => pair = false ∧ o = .normal a
    | f :: rest => Finishes δ (f.resume rest (value pair a b)) o
  | .denied => o = .denied
  | .fault => False

def CallsReturn (δ : State → Move) (r : Region) (more : Nat → Answer) :=
  ∀ n a b, more n = .ok a b → ∀ f : Saved Value, ∀ rest o,
    Finishes δ (f.resume rest (value r.pair a b)) o →
    Finishes δ ⟨r.target,argument (.word n),f::rest⟩ o

private theorem returned (h : finish pair v = some t)
    (exit : After δ tail pair o (t.run ty x more))
    (e : δ s = leave tail (eval x v)) : Finishes δ s o := by
  cases pair <;> cases v <;> try contradiction
  all_goals
    cases h
    cases tail with
    | nil =>
      simp only [Path.run,After] at exit
      obtain ⟨eq,rfl⟩ := exit
      first | contradiction | exact .stop e
    | cons => exact .more e exit

private theorem checked (c : Option Test) (body : Path) :
    (Path.check c body).run pair x more =
      if (c.map (Test.eval x)).getD true then body.run pair x more else .fault := by
  cases c <;> rfl

private theorem next (h : calculate t a b op = some (v,c))
    (ok : (c.map (Test.eval x)).getD true = true) (inf : Bool) (site : Origin) (k : Value → Move) :
    arithmetic t op inf site (a.atState x emptyValues) (b.atState x emptyValues) (fun n => k (.word n)) =
      k (v.atState x emptyValues) := by
  have e := calculate_sound h x emptyValues inf site k
  dsimp only at e
  exact (ite_eq_left ok).mp e

theorem walk_sound (h : walk p mode r fuel leaves s = some path)
    (base : r.inner = false → tail = [])
    (calls : CallsReturn (step p mode 0) r more)
    (exit : After (step p mode 0) tail (r.inner && r.pair) o (path.run r.pair x more)) :
    Finishes (step p mode 0) (realize x tail s) o := by
  induction fuel generalizing leaves s path x with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at h
    obtain ⟨op,atPC,h⟩ := Option.bind_eq_some_iff.mp h
    have pc : (realize x tail s).frame.fetch p (realize x tail s).id = some op := atPC
    have get : ∀ {i v}, s.frame.get i = some v →
        (realize x tail s).frame.get i = some (eval x v) := fun e => read e
    cases op with
    | access | memory => contradiction
    | const d t n =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      refine .more ?_ (ih h exit)
      simp only [step,pc,write,eval_cell,lit_sound e]
    | copy d src take =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      refine .more ?_ (ih h exit)
      simp only [step,pc,write,get e]
    | extend d src _ _ =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      refine .more ?_ (ih h exit)
      simp only [step,pc,write,get e]
    | trunc d src _ t =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      refine .more ?_ (ih h exit)
      simp only [step,pc,write,get e,eval,Expr.atState]
    | toSigned d src site =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      obtain ⟨_,rest,q⟩ := Option.bind_eq_some_iff.mp h
      cases q
      simp only [Path.run,Test.eval,Test.atState,Ty.bits,ite_true,decide_eq_true_eq] at exit
      split at exit
      · rename_i good
        refine .more ?_ (ih rest exit)
        simp only [step,pc,write,get e,eval,ite_eq_left good]
      · exact False.elim exit
    | jump j =>
      refine .more ?_ (ih h exit)
      rw [step,pc]; rfl
    | branch i y n =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      rename_i c
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨yes,ey,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨no,en,q⟩ := Option.bind_eq_some_iff.mp h
      cases q
      rw [Path.run] at exit
      split at exit
      · refine .more ?_ (ih ey exit)
        simp only [step,pc,get e,eval,‹c.eval x = true›]; rfl
      · refine .more ?_ (ih en exit)
        simp only [step,pc,get e,eval,Bool.eq_false_iff.mpr ‹c.eval x ≠ true›]; rfl
    | trap kind site =>
      change some (if mode = .contract ∧ kind = .requiresClause ∧ r.inner = false ∧ s.saved = []
        then Path.denied else .fault) = some path at h
      split at h
      · rename_i ok
        cases h
        obtain ⟨rfl,rfl,outer,empty⟩ := ok
        have denied : o = .denied := exit
        subst o
        refine .stop ?_
        rw [step,pc]
        simp only [realize,empty,base outer,List.map_nil,List.nil_append]
        rfl
      · cases h; exact False.elim exit
    | tuple d i j =>
      obtain ⟨a,ea,h⟩ := Option.bind_eq_some_iff.mp h
      cases a <;> try contradiction
      obtain ⟨b,eb,h⟩ := Option.bind_eq_some_iff.mp h
      cases b <;> try contradiction
      refine .more ?_ (ih h exit)
      simp only [step,pc,get ea,get eb,write,eval]
    | project d i high =>
      obtain ⟨a,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases a <;> try contradiction
      refine .more ?_ (ih h exit)
      cases high <;> simp only [step,pc,get e,write,eval,Bool.false_eq_true,ite_true,ite_false]
    | ret i =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases saved : s.saved with
      | nil =>
        rw [saved] at h
        apply returned h exit
        simp only [step,pc,get e]
        simp only [realize,saved,List.map_nil,List.nil_append]
      | cons f rest =>
        rw [saved] at h
        refine .more ?_ (ih h exit)
        simp only [step,pc,get e,resume]
        simp only [realize,saved,List.map_cons,List.cons_append,leave]
    | binary d t op inf i j site =>
      obtain ⟨a,ea,h⟩ := Option.bind_eq_some_iff.mp h
      cases a <;> try contradiction
      obtain ⟨b,eb,h⟩ := Option.bind_eq_some_iff.mp h
      cases b <;> try contradiction
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨v,c⟩,found,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨body,rest,q⟩ := Option.bind_eq_some_iff.mp h
      cases q
      rw [checked] at exit
      split at exit
      · rename_i ok
        refine .more ?_ (ih rest exit)
        rw [write,eval_cell]
        simp only [step,pc,get ea,get eb,eval]
        exact next found ok inf site (fun v => .more ((realize x tail s).write (.reg d) v))
      · exact False.elim exit
    | call d id i site =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      rename_i a
      by_cases hit : id = r.target
      · simp only [ite_eq_left hit] at h
        obtain ⟨body,rest,q⟩ := Option.bind_eq_some_iff.mp h
        cases q
        subst id
        rw [Path.run] at exit
        cases out : more (a.atState x emptyValues) with
        | denied | fault => rw [out] at exit; exact False.elim exit
        | ok u v =>
          rw [out] at exit
          have k := ih rest exit
          rw [bind] at k
          let t := realize x tail s
          refine .more ?_ (calls _ _ _ out ⟨t.id,t.frame,d⟩ t.saved o k)
          simp only [step,pc,get e,eval,Stack.enter,t]
      · simp only [ite_eq_right hit] at h
        refine .more ?_ (ih h exit)
        simp only [step,pc,get e,eval,enter]

private theorem initial_eq (p : Program) (x : Nat → Nat) :
    realize x [] (.top (initial p fun i => .num (.input i))) = start p x := by
  simp only [realize,Stack.top,start,mapFrame,initial,List.map_nil,List.nil_append]
  congr 2
  funext i
  cases i with
  | reg => rfl
  | slot i => by_cases h : i < p.params.length <;> simp [h,eval,Expr.atState]

private theorem argument_eq {id : Nat} (tail : List (Saved Value)) (n : Nat) :
    realize (fun _ => n) tail ⟨id,argument (.num (.input 0)),[]⟩ =
      ⟨id,argument (.word n),tail⟩ := by
  simp only [realize,argument,mapFrame,List.map_nil,List.nil_append]
  congr 2
  funext i
  cases i with
  | reg => rfl
  | slot i => cases i <;> rfl

theorem recur_sound {id : Nat} (h : walk p mode ⟨id,pair,true⟩ 128 2048
    ⟨id,argument (.num (.input 0)),[]⟩ = some body) (k : Nat) (inner : Bool) :
    CallsReturn (step p mode 0) ⟨id,pair,inner⟩ (recur pair body k) := by
  induction k generalizing inner with
  | zero => intro n a b e; contradiction
  | succ k ih =>
    intro n a b e f rest o cont
    rw [← argument_eq (f::rest) n]
    apply walk_sound h (by nofun) (ih true)
    rw [recur] at e
    rw [e]
    exact cont

theorem recover_sound (h : recover p mode = some b)
    (ok : (b.check c).run x k ≠ .fault) :
    ∃ o, Executes p mode x o ∧ o.observe = (b.check c).run x k := by
  unfold recover at h
  obtain ⟨id,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry,outer,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨body,inner,q⟩ := Option.bind_eq_some_iff.mp h
  cases q
  dsimp only [Body.check] at ok ⊢
  rw [Body.run] at ok ⊢
  by_cases admissible : (c.map (Test.eval x)).getD true = true
  · rw [ite_eq_left admissible] at ok ⊢
    let pair := f.result == .pair
    have sound {o} (exit : After (step p mode 0) [] false o
        (entry.run pair x (recur pair body k))) : Executes p mode x o := by
      rw [Executes,← initial_eq]
      exact walk_sound outer (fun _ => rfl) (recur_sound inner k false) exit
    change ∃ o, Executes p mode x o ∧ o.observe = (entry.run pair x (recur pair body k)).observe
    cases result : entry.run pair x (recur pair body k) with
    | fault => exact False.elim (ok (congrArg Answer.observe result))
    | denied => exact ⟨.denied,sound (by rw [result]; rfl),rfl⟩
    | ok a b => exact ⟨.normal a,sound (by rw [result]; exact ⟨rfl,rfl⟩),rfl⟩
  · rw [ite_eq_right admissible] at ok; contradiction

end Oath.BIR.Calls
