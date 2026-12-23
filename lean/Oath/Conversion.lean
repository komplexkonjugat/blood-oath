import Oath.Reduction

/- Conversion is joinability, with no bound on derivations. The diamond
   theorem makes it transitive. In particular it cannot change the rigid
   head of a type or identify the two Boolean constructors. -/
namespace Oath
open Term
variable {D : Defs}

inductive Red (D : Defs) (a : Term) : Term → Prop where
  | refl : Red D a a
  | step : Red D a b → Par D b c → Red D a c

def Conv (D : Defs) (a b : Term) := ∃ t, Red D a t ∧ Red D b t

theorem Red.trans (h : Red D a b) (p : Red D b c) : Red D a c := by
  induction p with
  | refl => exact h
  | step _ s ih => exact .step ih s

theorem Red.strip (h : Red D a b) (p : Par D a c) :
    ∃ d, Par D b d ∧ Red D c d := by
  induction h with
  | refl => exact ⟨_, p, .refl⟩
  | step _ s ih =>
    obtain ⟨_, t, r⟩ := ih
    obtain ⟨_, e, f⟩ := s.diamond t
    exact ⟨_, e, .step r f⟩

theorem Red.join (h : Red D a b) (p : Red D a c) : Conv D b c := by
  induction p with
  | refl => exact ⟨_, .refl, h⟩
  | step _ s ih =>
    obtain ⟨_, e, f⟩ := ih
    obtain ⟨_, t, r⟩ := f.strip s
    exact ⟨_, .step e t, r⟩

theorem Red.map {f : Term → Term} {D' : Defs} (h : Red D a b)
    (p : ∀ {s t}, Par D s t → Par D' (f s) (f t)) : Red D' (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | step _ s ih => exact .step ih (p s)

namespace Conv

@[refl] theorem refl (a : Term) : Conv D a a := ⟨_, .refl, .refl⟩

@[symm] theorem symm (h : Conv D a b) : Conv D b a := by
  obtain ⟨t, p, q⟩ := h
  exact ⟨t, q, p⟩

theorem trans (h : Conv D a b) (p : Conv D b c) : Conv D a c := by
  obtain ⟨_, r, s⟩ := h
  obtain ⟨_, t, u⟩ := p
  obtain ⟨_, e, f⟩ := s.join t
  exact ⟨_, r.trans e, u.trans f⟩

instance : Trans (Conv D) (Conv D) (Conv D) := ⟨trans⟩

theorem ofPar (s : Par D a b) : Conv D a b := ⟨_, .step .refl s, .refl⟩

theorem root (s : Root f a b) : Conv D (f ⋆ a) b := ofPar (.root s)

theorem map {f : Term → Term} {D' : Defs} (h : Conv D a b)
    (p : ∀ {s t}, Par D s t → Par D' (f s) (f t)) : Conv D' (f a) (f b) := by
  obtain ⟨_, e, g⟩ := h
  exact ⟨_, e.map p, g.map p⟩

theorem map₂ {f : Term → Term → Term} (h : Conv D a b) (p : Conv D c d)
    (q : ∀ {s t u v}, Par D s t → Par D u v → Par D (f s u) (f t v)) :
    Conv D (f a c) (f b d) :=
  trans (b := f b c) (h.map (f := (f · c)) (fun e => q e (.refl _)))
    (p.map (f := f b) (fun e => q (.refl _) e))

theorem app (h : Conv D f g) (p : Conv D a b) : Conv D (f ⋆ a) (g ⋆ b) :=
  map₂ (f := Term.app) h p Par.app
theorem arg (f : Term) (p : Conv D a b) : Conv D (f ⋆ a) (f ⋆ b) := app (.refl _) p
theorem fn (p : Conv D f g) (a : Term) : Conv D (f ⋆ a) (g ⋆ a) := app p (.refl _)
theorem pi (h : Conv D a c) (p : Conv D b d) : Conv D (pi a b) (pi c d) :=
  map₂ (f := Term.pi) h p Par.pi
theorem lam (h : Conv D a c) (p : Conv D b d) : Conv D (lam a b) (lam c d) :=
  map₂ (f := Term.lam) h p Par.lam
theorem inst (h : Conv D a c) (p : Conv D b d) : Conv D (inst a b) (inst c d) :=
  map₂ (f := Term.inst) h p Par.inst
theorem sub (h : Conv D a b) (σ : Nat → Term) : Conv D (sub σ a) (sub σ b) :=
  h.map (f := Term.sub σ) (fun s => s.sub fun _ => .refl _)
theorem rename (h : Conv D a b) (ρ : Nat → Nat) : Conv D (rename ρ a) (rename ρ b) :=
  h.map (f := Term.rename ρ) (fun s => s.rename ρ)

end Conv

/-- Inert heads. A product gets a tag distinct from every universe and
    primitive. No eliminator is classified as inert. -/
def tag : Term → Option Term
  | .pi _ _ => some (var 0)
  | .univ i => some (.univ i)
  | .con c => match c with
    | .natElim | .vecElim | .idElim | .first | .second | .boolElim | .boolElim1
    | .listElim | .listElim1 => none
    | _ => some (.con c)
  | .app f _ => tag f
  | _ => none

theorem Root.active (h : Root f a r) : tag f = none := by cases h <;> rfl

theorem Par.tag (p : Par D a b) (h : tag a = some k) : tag b = some k := by
  induction p with
  | app _ _ ih _ => exact ih h
  | contract r _ _ _ _ _ => rw [Oath.tag, r.active] at h; contradiction
  | delta => contradiction
  | _ => exact h

theorem Red.tag (p : Red D a b) (h : tag a = some k) : tag b = some k := by
  induction p with
  | refl => exact h
  | step _ s ih => exact s.tag ih

theorem Conv.tagEq (h : Conv D a b) (ha : tag a = some j) (hb : tag b = some k) : j = k := by
  obtain ⟨_, e, f⟩ := h
  exact Option.some.inj ((e.tag ha).symm.trans (f.tag hb))

theorem Red.rigidApp (h : Red D (f ⋆ a) c) (p : Oath.tag f = some k) :
    ∃ g b, c = g ⋆ b ∧ Red D f g ∧ Red D a b := by
  induction h with
  | refl => exact ⟨_, _, rfl, .refl, .refl⟩
  | step _ s ih =>
    obtain ⟨g,b,rfl,t,u⟩ := ih
    cases s with
    | app v w => exact ⟨_, _, rfl, .step t v, .step u w⟩
    | contract r =>
      have bad := (t.tag p).symm.trans r.active
      contradiction

theorem Red.product (h : Red D (pi a b) c) :
    ∃ x y, c = pi x y ∧ Red D a x ∧ Red D b y := by
  induction h with
  | refl => exact ⟨_, _, rfl, .refl, .refl⟩
  | step _ s ih =>
    obtain ⟨_,_,rfl,t,u⟩ := ih
    cases s with
    | pi v w => exact ⟨_, _, rfl, .step t v, .step u w⟩

namespace Conv
theorem appInj (h : Conv D (f ⋆ a) (g ⋆ b)) (p : tag f = some k) (q : tag g = some l) :
    Conv D f g ∧ Conv D a b := by
  obtain ⟨_, t, u⟩ := h
  obtain ⟨_,_,rfl,e,f⟩ := t.rigidApp p
  obtain ⟨_,_,he,g,h⟩ := u.rigidApp q
  cases he
  exact ⟨⟨_,e,g⟩, ⟨_,f,h⟩⟩

theorem piInj (h : Conv D (Term.pi a b) (Term.pi c d)) : Conv D a c ∧ Conv D b d := by
  obtain ⟨_, t, u⟩ := h
  obtain ⟨_,_,rfl,e,f⟩ := t.product
  obtain ⟨_,_,he,g,h⟩ := u.product
  cases he
  exact ⟨⟨_,e,g⟩, ⟨_,f,h⟩⟩

theorem listInj (h : Conv D (con .list ⋆ a) (con .list ⋆ b)) : Conv D a b :=
  (h.appInj rfl rfl).2

theorem vectorInj (h : Conv D (con .vector ⋆ a ⋆ i) (con .vector ⋆ b ⋆ j)) :
    Conv D a b ∧ Conv D i j := by
  obtain ⟨e, f⟩ := h.appInj rfl rfl
  exact ⟨(e.appInj rfl rfl).2, f⟩

theorem sigmaInj (h : Conv D (con .sigma ⋆ a ⋆ p) (con .sigma ⋆ b ⋆ q)) :
    Conv D a b ∧ Conv D p q := by
  obtain ⟨e, f⟩ := h.appInj rfl rfl
  exact ⟨(e.appInj rfl rfl).2, f⟩

theorem idInj (h : Conv D (con .id ⋆ a ⋆ x ⋆ y) (con .id ⋆ b ⋆ u ⋆ v)) :
    Conv D a b ∧ Conv D x u ∧ Conv D y v := by
  obtain ⟨e, f⟩ := h.appInj rfl rfl
  obtain ⟨g, k⟩ := e.appInj rfl rfl
  exact ⟨(g.appInj rfl rfl).2, k, f⟩

theorem univInj (h : Conv D (univ i) (univ j)) : i = j :=
  Term.univ.inj (h.tagEq rfl rfl)

theorem boolNe (h : Conv D (con .yes) (con .no)) : False := by
  have e : con .yes = con .no := h.tagEq rfl rfl
  contradiction

end Conv
end Oath
