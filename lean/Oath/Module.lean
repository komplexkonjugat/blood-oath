import Oath.Infer

/- A table denotes its final term after expanding backward references.
   The table layer only shares syntax. An occurrence under a different
   context is always checked again. -/
namespace Oath

inductive Node where
  | var (index : Nat)
  | univ (level : Nat)
  | pi (domain body : Nat)
  | lam (domain body : Nat)
  | app (callee argument : Nat)
  | con (op : Prim)
  | glob (slot : Nat)
  deriving Repr

abbrev Terms := List Node

structure Declaration where
  name : String
  statement : Terms
  definition : Option Terms := none
  deriving Repr

abbrev Module := List Declaration

def expand (slots : Nat) (a : Array Term) : Node → Option Term
  | .var i => if i < maxDepth then some (.var i) else none
  | .univ i => if i < 32 then some (.univ i) else none
  | .glob i => if i < slots then some (.glob i) else none
  | .con c => some (.con c)
  | .app i j => Term.app <$> a[i]? <*> a[j]?
  | .pi i j => Term.pi <$> a[i]? <*> a[j]?
  | .lam i j => Term.lam <$> a[i]? <*> a[j]?

def table (slots : Nat) (nodes : Terms) : Option Term := do
  guard (nodes.length ≤ 8192)
  let a ← nodes.foldlM (fun acc n => acc.push <$> expand slots acc n) #[]
  a.back?

def validLabel (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 64 && !(s.toList.head?.any Char.isDigit) &&
    s.toList.all (fun c => c.isAlphanum || c == '_')

def bounded (m : Module) (proofs : List Terms) : Bool :=
  !m.isEmpty && m.length ≤ 512 && proofs.length ≤ m.length &&
  m.all (fun d => validLabel d.name) && decide (m.map Declaration.name).Nodup &&
  (m.map fun d => d.statement.length + (d.definition.getD []).length).sum +
    (proofs.map List.length).sum ≤ 32768

/-- Declaration rules consume exactly the theorem witnesses in order.
    Names play no role in resolving a reference. There is no rule for a
    missing body, a forward reference, or a leftover proof. -/
inductive Derives : Env → Module → List Terms → Env → Prop where
  | done : Derives E [] [] E
  | defn : d.definition = some body → table E.length d.statement = some A →
      table E.length body = some t → Checks E t A →
      Derives (E ++ [⟨A,t,true⟩]) ds ps F → Derives E (d :: ds) ps F
  | thm : d.definition = none → table E.length d.statement = some A →
      table E.length proof = some t → Checks E t A →
      Derives (E ++ [⟨A,t,false⟩]) ds ps F → Derives E (d :: ds) (proof :: ps) F

def ModuleDerivable (m : Module) (proofs : List Terms) :=
  bounded m proofs = true ∧ ∃ E, Derives [] m proofs E

theorem Derives.valid (h : Derives E m ps F) (v : Valid E) : Valid F := by
  induction h with
  | done => exact v
  | defn _ _ _ c _ ih | thm _ _ _ c _ ih => exact ih (.extend v c)

def checkDecls (E : Env) (v : Valid E) :
    (m : Module) → (ps : List Terms) → Checked (Derives E m ps)
  | [], [] => pure ⟨E,.done⟩
  | [], _ :: _ => failure
  | d :: ds, ps => do
    tick
    match a : table E.length d.statement with
    | none => failure
    | some A =>
      match k : d.definition with
      | some body =>
        match b : table E.length body with
        | none => failure
        | some t =>
          let c ← declare E v A t
          let r ← checkDecls (E ++ [⟨A,t,true⟩]) (.extend v c.down) ds ps
          return ⟨r.val, .defn k a b c.down r.property⟩
      | none =>
        match e : ps with
        | [] => failure
        | proof :: rest =>
          match b : table E.length proof with
          | none => failure
          | some t =>
            let c ← declare E v A t
            let r ← checkDecls (E ++ [⟨A,t,false⟩]) (.extend v c.down) ds rest
            return ⟨r.val, by rw [e]; exact .thm k a b c.down r.property⟩

def checkModule (fuel : Nat) (m : Module) (proofs : List Terms) : Bool :=
  bounded m proofs && ((checkDecls [] .start m proofs).run fuel).isSome

theorem checkModule_sound (fuel : Nat) (m : Module) (proofs : List Terms) :
    checkModule fuel m proofs = true → ModuleDerivable m proofs := by
  intro h
  obtain ⟨bounds,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨⟨E,derivation⟩,_⟩,_⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨bounds,E,derivation⟩

theorem checkModule_zero (m : Module) (proofs : List Terms) : checkModule 0 m proofs = false := by
  cases m with
  | nil => rfl
  | cons d ds =>
    unfold checkModule
    rw [Bool.and_eq_false_iff]
    exact Or.inr rfl

end Oath
