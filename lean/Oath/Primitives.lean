import Oath.Elimination

/- Realize each constant at its actual de Bruijn signature. In the
   eliminators, the premises for the step cases are obtained by applying
   the semantic step function supplied by the caller. -/
namespace Oath.Model
open Term
variable {D : Defs}

private abbrev Realizes (D : Defs) (c : Prim) :=
  Has D (con c) (sub var (signature c))

private theorem natElim : Realizes D .natElim := by
  refine Has.bind (.bind .natural fun _ _ => .universe) fun P p =>
    Has.bind (p.ap (.ofNat (.zero (.refl _)))).type fun z base =>
    Has.bind (.bind .natural fun n k => .bind (p.ap k).type fun _ _ =>
      (p.ap (.ofNat (.succ k.number (.refl _)))).type) fun s step =>
    Has.bind .natural fun x v => ?_
  exact numberInduction (P := P) base (fun _ _ k r => (step.ap k).ap r) v.number

private theorem boolElim (op : c = .boolElim ∨ c = .boolElim1) : Realizes D c := by
  rcases op with rfl | rfl
  all_goals
    refine Has.bind (.bind .boolean fun _ _ => .universe) fun P p =>
      Has.bind (p.ap (.ofBool (.inl (.refl _)))).type fun t a =>
      Has.bind (p.ap (.ofBool (.inr (.refl _)))).type fun f b =>
      Has.bind .boolean fun x v => ?_
    first
      | exact boolCases .bt .bf a b v.bit
      | exact boolCases .bt1 .bf1 a b v.bit

private theorem vecElim : Realizes D .vecElim := by
  refine Has.bind .universe fun A a =>
    Has.bind (.bind .natural fun _ _ => .bind a.type.vector fun _ _ => .universe) fun P p =>
    Has.bind (((p.ap (.ofNat (.zero (.refl _)))).ap
      (.ofCode (vecCode a.type) (.nil (.refl _) (.refl _)))).type) fun z base =>
    Has.bind ?_ fun s step =>
    Has.bind .natural fun n _ =>
    Has.bind a.type.vector fun ys v => ?_
  · refine Form.bind .natural fun k hk =>
      Form.bind a.type fun x hx =>
      Form.bind a.type.vector fun xs tail =>
      Form.bind ((p.ap hk).ap tail).type fun _ _ => ?_
    exact ((p.ap (.ofNat (.succ hk.number (.refl _)))).ap
      (.ofCode (vecCode a.type) (.cons hk.number hx (tail.read (vecCode a.type))
        (.refl _) (.refl _)))).type
  · exact vecInduction (P := P) a.type base
      (fun _ _ _ _ k x xs r => (((step.ap k).ap x).ap xs).ap r) (v.read (vecCode a.type))

private theorem listElim (op : c = .listElim ∨ c = .listElim1) : Realizes D c := by
  rcases op with rfl | rfl
  all_goals
    refine Has.bind .universe fun A a =>
      Has.bind (.bind a.type.sequence fun _ _ => .universe) fun P p =>
      Has.bind (p.ap (.ofCode (seqCode a.type) (.empty (.refl _)))).type fun z base =>
      Has.bind ?_ fun s step =>
      Has.bind a.type.sequence fun ys v => ?_
    · refine Form.bind a.type fun x hx =>
        Form.bind a.type.sequence fun xs tail =>
        Form.bind (p.ap tail).type fun _ _ => ?_
      exact (p.ap (.ofCode (seqCode a.type)
        (.link hx (tail.read (seqCode a.type)) (.refl _)))).type
    · first
      | exact seqInduction .lz (fun _ _ => .ls) a.type base
          (fun _ _ _ x xs r => ((step.ap x).ap xs).ap r) (v.read (seqCode a.type))
      | exact seqInduction .lz1 (fun _ _ => .ls1) a.type base
          (fun _ _ _ x xs r => ((step.ap x).ap xs).ap r) (v.read (seqCode a.type))

private theorem idElim : Realizes D .idElim := by
  refine Has.bind .universe fun A a =>
    Has.bind a.type fun x value =>
    Has.bind (.bind a.type fun _ _ => .bind .path fun _ _ => .universe) fun P p =>
    Has.bind ((p.ap value).ap (.ofPath ⟨.refl _, .refl _⟩)).type fun d base =>
    Has.bind a.type fun y _ =>
    Has.bind .path fun proof v => ?_
  exact pathInduction (P := P) base v.path

private theorem sigma : Realizes D .sigma := by
  refine Has.bind .universe fun A a =>
    Has.bind (.bind a.type fun _ _ => .universe) fun B b => Has.encode ?_
  refine ⟨_, .sigma (Y := fun x => El D (below D 0) (B ⋆ x)) a.decode.code ?_ (.refl _)⟩
  intro x hx
  rw [← absolute a.decode] at hx
  exact (b.ap hx).decode.code

private theorem pair : Realizes D .pair := by
  refine Has.bind .universe fun A a =>
    Has.bind (.bind a.type fun _ _ => .universe) fun B b =>
    Has.bind a.type fun x hx =>
    Has.bind (b.ap hx).type fun y hy => ?_
  exact .ofCode (pairCode a.type (fun _ p => (b.ap p).type)) ⟨x,y,hx,hy,.refl _⟩

private theorem first : Realizes D .first := by
  refine Has.bind .universe fun A a =>
    Has.bind (.bind a.type fun _ _ => .universe) fun B b => ?_
  have pairTy := pairCode (B := B) a.type (fun _ p => (b.ap p).type)
  refine Has.bind ⟨_,pairTy⟩ fun z v => ?_
  obtain ⟨x,y,hx,_,e⟩ := v.read pairTy
  exact hx.change ((Conv.arg _ e).trans (.root .fst)).symm

private theorem second : Realizes D .second := by
  refine Has.bind .universe fun A a =>
    Has.bind (.bind a.type fun _ _ => .universe) fun B b => ?_
  have pairTy := pairCode (B := B) a.type (fun _ p => (b.ap p).type)
  refine Has.bind ⟨_,pairTy⟩ fun z v => ?_
  obtain ⟨x,y,_,hy,e⟩ := v.read pairTy
  have fst := (Conv.arg (con .first ⋆ A ⋆ B) e).trans (.root .fst)
  exact (hy.cast (.arg B fst.symm)).change ((Conv.arg _ e).trans (.root .snd)).symm

theorem primitive (D : Defs) (c : Prim) : Has D (con c) (signature c) := by
  suffices r : Realizes D c by simpa [Realizes] using r
  cases c with
  | nat => exact .encode ⟨_,.nat (.refl _)⟩
  | zero => exact .ofNat (.zero (.refl _))
  | succ => exact .bind .natural fun _ n => .ofNat (.succ n.number (.refl _))
  | natElim => exact natElim
  | bool => exact .encode ⟨_,.bool (.refl _)⟩
  | yes => exact .ofBool (.inl (.refl _))
  | no => exact .ofBool (.inr (.refl _))
  | boolElim => exact boolElim (.inl rfl)
  | boolElim1 => exact boolElim (.inr rfl)
  | vector =>
    exact .bind .universe fun _ a => .bind .natural fun _ _ =>
      .encode ⟨_, .vec a.decode.code (.refl _)⟩
  | nil => exact .bind .universe fun _ a => .ofCode (vecCode a.type) (.nil (.refl _) (.refl _))
  | cons =>
    exact .bind .universe fun _ a => .bind .natural fun _ n =>
      .bind a.type fun _ x => .bind a.type.vector fun _ xs =>
      .ofCode (vecCode a.type) (.cons n.number x (xs.read (vecCode a.type)) (.refl _) (.refl _))
  | vecElim => exact vecElim
  | list => exact .bind .universe fun _ a => .encode ⟨_, .list a.decode.code (.refl _)⟩
  | empty => exact .bind .universe fun _ a => .ofCode (seqCode a.type) (.empty (.refl _))
  | link =>
    exact .bind .universe fun _ a => .bind a.type fun _ x => .bind a.type.sequence fun _ xs =>
      .ofCode (seqCode a.type) (.link x (xs.read (seqCode a.type)) (.refl _))
  | listElim => exact listElim (.inl rfl)
  | listElim1 => exact listElim (.inr rfl)
  | id =>
    exact .bind .universe fun _ a => .bind a.type fun _ _ => .bind a.type fun _ _ =>
      .encode ⟨_, .path (.refl _)⟩
  | refl => exact .bind .universe fun _ a => .bind a.type fun _ _ => .ofPath ⟨.refl _,.refl _⟩
  | idElim => exact idElim
  | sigma => exact sigma
  | pair => exact pair
  | first => exact first
  | second => exact second

end Oath.Model
