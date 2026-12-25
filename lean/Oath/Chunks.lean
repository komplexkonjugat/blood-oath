import Oath.Segments

/- Split the synthesis of a single large proof. A chunk either runs
   `synth` or plugs checked subcomputations into its own continuations.
   At each cut, pin the *entire* batch (including pending arguments),
   the local context, recursion depth and both counter values. A stale
   cut can only fail; it cannot change the cost or result of a run. -/
namespace Oath.Segments
open Term

def Restricts (a b : Run α) : Prop :=
  ∀ ⦃gas out⦄, a.run gas = some out → b.run gas = some out

theorem Restricts.same (a : Run α) : Restricts a a := fun _ _ h => h

theorem Restricts.bind {a b : Run α} {f g : α → Run β}
    (h : Restricts a b) (k : ∀ x, Restricts (f x) (g x)) :
    Restricts (a >>= f) (b >>= g) := by
  intro gas out r
  simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at r ⊢
  obtain ⟨⟨x,n⟩,s,t⟩ := r
  exact ⟨_,h s,k x t⟩

structure Chunk {E : Env} (v : Valid E) (d : Nat) (Γ : Ctx) (t : Term) where
  run : Run (Batch (Ty E Γ t))
  sound : Restricts run (synth E v d Γ t)

namespace Chunk
variable {E : Env} {v : Valid E} {Γ : Ctx} {d : Nat}

def whole (v : Valid E) (d : Nat) (Γ : Ctx) (t : Term) : Chunk v d Γ t :=
  ⟨_,.same _⟩

def lam (a : Chunk v d Γ A) (b : Chunk v d (A::Γ) t) : Chunk v (d+1) Γ (.lam A t) :=
  ⟨abstractBody E v a.run b.run,by
    rw [synth]
    unfold abstractBody
    apply (Restricts.same tick).bind; intro
    apply a.sound.bind; intro
    apply (Restricts.same _).bind; intro
    apply (Restricts.same _).bind; intro
    exact b.sound.bind (fun _ => .same _)⟩

def app (a : Chunk v d Γ f) (b : Chunk v d Γ x) : Chunk v (d+1) Γ (f ⋆ x) :=
  ⟨applyBody E v a.run b.run,by
    rw [synth]
    unfold applyBody
    apply (Restricts.same tick).bind; intro
    apply a.sound.bind; intro
    apply (Restricts.same _).bind; intro w
    split
    · apply (Restricts.same _).bind; intro
      exact b.sound.bind (fun _ => .same _)
    · exact .same _⟩

def observe (c : Chunk v d Γ t) (gas : Nat) :=
  (c.run.run gas).map fun (b,k) => (b.term,b.args,k)

private theorem extract {c : Chunk v d Γ t}
    (h : c.observe gas = some (u,xs,k)) :
    ∃ p, (synth E v d Γ t).run gas = some (⟨u,xs,p⟩,k) := by
  obtain ⟨⟨⟨_,_,p⟩,_⟩,r,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨p,c.sound r⟩

def cut (c : Chunk v d Γ t) (gas : Nat) (u : Term) (xs : List Term) (k : Nat)
    (h : c.observe gas = some (u,xs,k)) : Chunk v d Γ t :=
  ⟨fun n => if n = gas then some (⟨u,xs,(extract h).choose⟩,k) else none,by
    intro n out r
    change (if n = gas then some _ else none) = some out at r
    split at r
    · subst n
      cases r
      exact (extract h).choose_spec
    · contradiction⟩

theorem declareStep {c : Chunk v maxDepth [] t}
    (ok : ((declareWith E v A t c.run).run f).map Prod.snd = some z) :
    ((declare E v A t).run f).map Prod.snd = some z := by
  have refinement : Restricts (declareWith E v A t c.run) (declare E v A t) := by
    unfold declare declareWith
    apply (Restricts.same _).bind; intro
    apply (Restricts.same _).bind; intro
    exact c.sound.bind (fun _ => .same _)
  obtain ⟨out,h,eq⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨out,refinement h,eq⟩

end Chunk

structure Split {E : Env} (v : Valid E) where
  statement : Term
  body : Term
  slots : Nat
  source : Terms
  expanded : table slots source = some body
  piece : Chunk v maxDepth [] body

theorem splitStep {E : Env} {v : Valid E} (s : Split v) {d : Declaration}
    (defn : d.definition = none)
    (a : table E.length d.statement = some s.statement)
    (size : E.length = s.slots)
    (stream : proof = s.source)
    (ok : ((declareWith E v s.statement s.body s.piece.run).run f).map Prod.snd = some z) :
    remaining v [d] [proof] (f+1) = some z := by
  exact theoremStep v defn a (by rw [size,stream]; exact s.expanded) (Chunk.declareStep ok)

end Oath.Segments
