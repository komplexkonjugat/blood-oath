import Oath.Typing

namespace Oath
open Term
variable {E F : Env} {Γ : Ctx}

def Extends (D D' : Defs) := ∀ ⦃i t⦄, D i = some t → D' i = some t

theorem Par.extend (h : Par D a b) (p : Extends D D') : Par D' a b := by
  induction h with
  | delta e c => exact .delta (p e) c
  | contract r _ _ s i j => exact .contract r i j s
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | _ => exact .refl _

theorem Conv.extend (h : Conv D a b) (p : Extends D D') : Conv D' a b :=
  h.map (f := id) (fun s => s.extend p)

def Prefix (E F : Env) := ∀ ⦃i : Nat⦄ ⦃b : Binding⦄, E[i]? = some b → F[i]? = some b

theorem Prefix.defs (h : Prefix E F) : Extends (defs E) (defs F) := by
  intro i t e
  unfold Oath.defs at *
  cases p : E[i]? with
  | none => simp [p] at e
  | some b => rw [h p, ← p]; exact e

theorem Prefix.take (E : Env) (n : Nat) : Prefix (E.take n) E := by
  intro i b h
  simp [List.getElem?_take] at h
  exact h.2

theorem Ty.extend (h : Ty E Γ t A) (p : Prefix E F) : Ty F Γ t A := by
  induction h with
  | var l => exact .var l
  | con => exact .con
  | glob e c => exact .glob (p e) c
  | univ => exact .univ
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => exact .app i j
  | conv _ eq i => exact .conv i (eq.extend p.defs)

theorem Valid.delta (v : Valid E) {i : Nat} {b : Binding} (get : E[i]? = some b)
    (e : defs E i = some t) : Ty E Γ t b.ty := by
  simp [defs, get] at e
  obtain ⟨_,rfl⟩ := e
  obtain ⟨_,rfl,_,⟨_,h⟩,p⟩ := v.checked get
  have w := (p.extend (Prefix.take E i)).rename (Δ := Γ) (ρ := id)
    (by intro i A l; cases l)
  rw [h.closed.rename, p.closed.rename] at w
  exact w

theorem Ty.appInv (h : Ty E Γ (f ⋆ x) C) :
    ∃ A B, Ty E Γ f (Term.pi A B) ∧ Ty E Γ x A ∧ Conv (defs E) (Term.inst B x) C := by
  generalize he : f ⋆ x = t at h
  induction h with
  | app u v _ _ => cases he; exact ⟨_, _, u, v, .refl _⟩
  | conv _ eq ih =>
    obtain ⟨a, b, p, q, e⟩ := ih he
    exact ⟨a, b, p, q, e.trans eq⟩
  | _ => cases he

theorem Ty.lamInv (h : Ty E Γ (Term.lam A t) C) :
    ∃ B, Ty E (A :: Γ) t B ∧ Conv (defs E) (Term.pi A B) C := by
  generalize he : Term.lam A t = u at h
  induction h with
  | lam _ v _ _ => cases he; exact ⟨_, v, .refl _⟩
  | conv _ eq ih =>
    obtain ⟨b, q, e⟩ := ih he
    exact ⟨b, q, e.trans eq⟩
  | _ => cases he

/- Inversion on a partial application of a primitive collects the actual
   typed arguments and a conversion from the instantiated result. Using
   simultaneous substitution avoids having to normalize open arguments. -/
def View (E : Env) (Γ : Ctx) (f A : Term) (H : Prop) :=
  ∀ ⦃R⦄, Ty E Γ f R → H ∧ Conv (defs E) A R

theorem headView (c : Prim) : View E Γ (con c) (sub var (signature c)) True := by
  rw [sub_var]
  intro R h
  refine ⟨trivial, ?_⟩
  generalize he : con c = t at h
  induction h with
  | con => cases he; exact .refl _
  | conv _ eq ih => exact (ih he).trans eq
  | _ => cases he

theorem View.arg (v : View E Γ f (sub σ (pi A B)) H) (x : Term) :
    View E Γ (f ⋆ x) (sub (push x σ) B) (H ∧ Ty E Γ x (sub σ A)) := by
  intro R h
  obtain ⟨_,_,p,q,e⟩ := h.appInv
  obtain ⟨prev,eq⟩ := v p
  rw [sub] at eq
  obtain ⟨eq₁,eq₂⟩ := eq.piInj
  have eq' := eq₂.inst (.refl x)
  rw [inst_up] at eq'
  exact ⟨⟨prev,q.conv eq₁.symm⟩,eq'.trans e⟩

theorem Ty.ap (p : Ty E Γ f (Term.sub σ (Term.pi A B))) (q : Ty E Γ x (Term.sub σ A)) :
    Ty E Γ (f ⋆ x) (Term.sub (push x σ) B) := by
  rw [Term.sub] at p
  have h := p.app q
  rw [inst_up] at h
  exact h

theorem Ty.prim (c : Prim) : Ty E Γ (Term.con c) (Term.sub Term.var (signature c)) := by
  rw [sub_var]
  exact .con

theorem beta_preserves (h : Ty E Γ (lam A t ⋆ x) T) : Ty E Γ (inst t x) T := by
  obtain ⟨_,_,p,q,e⟩ := h.appInv
  obtain ⟨_,b,eq⟩ := p.lamInv
  obtain ⟨u,v⟩ := eq.piInj
  exact (b.inst (q.conv u.symm)).conv ((v.inst (.refl _)).trans e)

theorem succ_preserves (h : Ty E Γ (con .natElim ⋆ P ⋆ z ⋆ s ⋆ (con .succ ⋆ n)) T) :
    Ty E Γ (s ⋆ n ⋆ (con .natElim ⋆ P ⋆ z ⋆ s ⋆ n)) T := by
  obtain ⟨⟨⟨⟨⟨_,p⟩,q⟩,u⟩,scrut⟩,e⟩ :=
    ((((headView .natElim).arg P).arg z).arg s).arg _ h
  obtain ⟨⟨_,hn⟩,_⟩ := (headView .succ).arg n scrut
  have ih := ((((Ty.prim .natElim).ap p).ap q).ap u).ap hn
  exact ((u.ap hn).ap ih).conv e

theorem vec_nil_preserves (h : Ty E Γ (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ m ⋆ (con .nil ⋆ A')) T) :
    Ty E Γ z T := by
  obtain ⟨⟨⟨⟨⟨_,base⟩,_⟩,_⟩,scrut⟩,e⟩ :=
    ((((((headView .vecElim).arg A).arg P).arg z).arg s).arg m).arg _ h
  obtain ⟨_,eq⟩ := (headView .nil).arg A' scrut
  obtain ⟨a,n⟩ := eq.vectorInj
  exact base.conv ((Conv.app (.arg P n) (.arg (con .nil) a.symm)).trans e)

theorem vec_cons_preserves (h : Ty E Γ
    (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ m ⋆ (con .cons ⋆ A' ⋆ n ⋆ x ⋆ xs)) T) :
    Ty E Γ (s ⋆ n ⋆ x ⋆ xs ⋆ (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ n ⋆ xs)) T := by
  obtain ⟨⟨⟨⟨⟨⟨⟨_,a⟩,p⟩,base⟩,step⟩,_⟩,scrut⟩,e⟩ :=
    ((((((headView .vecElim).arg A).arg P).arg z).arg s).arg m).arg _ h
  obtain ⟨⟨⟨⟨_,hn⟩,hx⟩,hxs⟩,eq⟩ := ((((headView .cons).arg A').arg n).arg x).arg xs scrut
  obtain ⟨ea,en⟩ := eq.vectorInj
  have elem := hx.conv ea
  have tail := hxs.conv ((Conv.arg (con .vector) ea).fn n)
  have ih := ((((((Ty.prim .vecElim).ap a).ap p).ap base).ap step).ap hn).ap tail
  have body := (((step.ap hn).ap elem).ap tail).ap ih
  have cons := (((Conv.arg (con .cons) ea.symm).fn n).fn x).fn xs
  exact body.conv ((Conv.app (.arg P en) cons).trans e)

theorem id_preserves (h : Ty E Γ
    (con .idElim ⋆ A ⋆ x ⋆ P ⋆ d ⋆ y ⋆ (con .refl ⋆ A' ⋆ x')) T) : Ty E Γ d T := by
  obtain ⟨⟨⟨⟨_,base⟩,_⟩,scrut⟩,e⟩ :=
    ((((((headView .idElim).arg A).arg x).arg P).arg d).arg y).arg _ h
  obtain ⟨_,eq⟩ := ((headView .refl).arg A').arg x' scrut
  obtain ⟨ea,ex,ey⟩ := eq.idInj
  have path := Conv.app (.arg (con .refl) ea.symm) ex.symm
  exact base.conv ((Conv.app (.arg P (ex.symm.trans ey)) path).trans e)

theorem first_preserves (h : Ty E Γ
    (con .first ⋆ A ⋆ B ⋆ (con .pair ⋆ A' ⋆ B' ⋆ x ⋆ y)) T) : Ty E Γ x T := by
  obtain ⟨⟨_,scrut⟩,e⟩ := (((headView .first).arg A).arg B).arg _ h
  obtain ⟨⟨⟨_,hx⟩,_⟩,eq⟩ := ((((headView .pair).arg A').arg B').arg x).arg y scrut
  exact hx.conv (eq.sigmaInj.1.trans e)

theorem second_preserves (h : Ty E Γ
    (con .second ⋆ A ⋆ B ⋆ (con .pair ⋆ A' ⋆ B' ⋆ x ⋆ y)) T) : Ty E Γ y T := by
  obtain ⟨⟨_,scrut⟩,e⟩ := (((headView .second).arg A).arg B).arg _ h
  obtain ⟨⟨_,hy⟩,eq⟩ := ((((headView .pair).arg A').arg B').arg x).arg y scrut
  have proj : Conv (defs E) (con .first ⋆ A ⋆ B ⋆ (con .pair ⋆ A' ⋆ B' ⋆ x ⋆ y)) x :=
    .root .fst
  exact hy.conv ((eq.sigmaInj.2.app proj.symm).trans e)

/- The level-one list eliminator recurs at level one. Both cases have
   the same dependent step, but different motive sorts. -/
theorem list_empty_preserves (c : Prim) (op : c = .listElim ∨ c = .listElim1)
    (h : Ty E Γ (con c ⋆ A ⋆ P ⋆ z ⋆ s ⋆ (con .empty ⋆ A')) T) : Ty E Γ z T := by
  rcases op with rfl | rfl
  all_goals
    first
      | obtain ⟨⟨⟨⟨_,base⟩,_⟩,scrut⟩,e⟩ :=
          (((((headView .listElim).arg A).arg P).arg z).arg s).arg _ h
      | obtain ⟨⟨⟨⟨_,base⟩,_⟩,scrut⟩,e⟩ :=
          (((((headView .listElim1).arg A).arg P).arg z).arg s).arg _ h
    obtain ⟨_,eq⟩ := (headView .empty).arg A' scrut
    exact base.conv ((Conv.arg P (.arg (con .empty) eq.listInj.symm)).trans e)

theorem list_link_preserves (c : Prim) (op : c = .listElim ∨ c = .listElim1)
    (h : Ty E Γ (con c ⋆ A ⋆ P ⋆ z ⋆ s ⋆ (con .link ⋆ A' ⋆ x ⋆ xs)) T) :
    Ty E Γ (s ⋆ x ⋆ xs ⋆ (con c ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs)) T := by
  rcases op with rfl | rfl
  all_goals
    first
      | obtain ⟨⟨⟨⟨⟨⟨_,a⟩,p⟩,base⟩,step⟩,scrut⟩,e⟩ :=
          (((((headView .listElim).arg A).arg P).arg z).arg s).arg _ h
      | obtain ⟨⟨⟨⟨⟨⟨_,a⟩,p⟩,base⟩,step⟩,scrut⟩,e⟩ :=
          (((((headView .listElim1).arg A).arg P).arg z).arg s).arg _ h
    obtain ⟨⟨⟨_,hx⟩,hxs⟩,eq⟩ := (((headView .link).arg A').arg x).arg xs scrut
    have elem := hx.conv eq.listInj
    have tail := hxs.conv (Conv.arg (con .list) eq.listInj)
    have lnk := ((Conv.arg (con .link) eq.listInj.symm).fn x).fn xs
    apply Ty.conv _ ((Conv.arg P lnk).trans e)
    apply ((step.ap elem).ap tail).ap
    first
      | exact (((((Ty.prim .listElim).ap a).ap p).ap base).ap step).ap tail
      | exact (((((Ty.prim .listElim1).ap a).ap p).ap base).ap step).ap tail

theorem Root.preserves (r : Root f a t) (h : Ty E Γ (f ⋆ a) T) : Ty E Γ t T := by
  cases r with
  | beta => exact beta_preserves h
  | ns => exact succ_preserves h
  | nz =>
    obtain ⟨⟨⟨⟨_,base⟩,_⟩,_⟩,e⟩ := ((((headView .natElim).arg _).arg _).arg _).arg _ h
    exact base.conv e
  | vz => exact vec_nil_preserves h
  | vs => exact vec_cons_preserves h
  | j => exact id_preserves h
  | fst => exact first_preserves h
  | snd => exact second_preserves h
  | bt | bf =>
    obtain ⟨⟨⟨⟨_,yes⟩,no⟩,_⟩,e⟩ := ((((headView .boolElim).arg _).arg _).arg _).arg _ h
    first | exact yes.conv e | exact no.conv e
  | bt1 | bf1 =>
    obtain ⟨⟨⟨⟨_,yes⟩,no⟩,_⟩,e⟩ := ((((headView .boolElim1).arg _).arg _).arg _).arg _ h
    first | exact yes.conv e | exact no.conv e
  | lz => exact list_empty_preserves _ (.inl rfl) h
  | ls => exact list_link_preserves _ (.inl rfl) h
  | lz1 => exact list_empty_preserves _ (.inr rfl) h
  | ls1 => exact list_link_preserves _ (.inr rfl) h

theorem preservation (v : Valid E) (h : Ty E Γ a A) (s : Par (defs E) a b) : Ty E Γ b A := by
  induction h generalizing b with
  | var l => cases s; exact .var l
  | con => cases s; exact .con
  | univ => cases s; exact .univ
  | glob e cl =>
    cases s with
    | glob => exact .glob e cl
    | delta p _ => exact v.delta e p
  | pi _ _ i j =>
    cases s with
    | pi p q => exact .pi (i p) ((j q).changeDomain (.ofPar p))
  | lam _ _ i j =>
    cases s with
    | lam p q =>
      have eq := Conv.ofPar p
      exact .conv (.lam (i p) ((j q).changeDomain eq)) (.pi eq.symm (.refl _))
  | app _ _ i j =>
    cases s with
    | app p q => exact .conv (.app (i p) (j q)) (.inst (.refl _) (Conv.ofPar q).symm)
    | contract _ p q r =>
      exact .conv (r.preserves (.app (i p) (j q))) (.inst (.refl _) (Conv.ofPar q).symm)
  | conv _ eq i => exact .conv (i s) eq

theorem Red.preserves (v : Valid E) (h : Ty E Γ a A) (s : Red (defs E) a b) : Ty E Γ b A := by
  induction s with
  | refl => exact h
  | step _ p ih => exact preservation v ih p

end Oath
