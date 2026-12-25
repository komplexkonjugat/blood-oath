import Replay

/- A replay hint for large, highly shared theorem tables. The elaborator
   proposes a partition and counter readings. Each reading must hold by
   kernel reduction, as must the two original table expansions and final
   declaration check. Nothing here is an input to the standalone checker. -/
namespace Replay
open Oath Oath.Segments Lean Meta

private structure Piece where
  code : Lean.Expr
  gas : Nat
  left : Nat
  head : Oath.Term
  args : List Oath.Term
  pending : Nat

-- Definitional equality shares repeated subterms of a batch. Construct
-- an ordinary auxiliary theorem (also exported for independent checking)
-- to release the reduction before checking the next piece.
private def Piece.seal (p : Piece) : MetaM Piece := do
  let g := toExpr p.gas
  let lhs ← mkAppM ``Chunk.observe #[p.code,g]
  let rhs := ShareCommon.shareCommon' (toExpr (some (p.head,p.args,p.left)))
  let h ← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs)
  let code ← mkAppM ``Chunk.cut #[p.code,g,toExpr p.head,toExpr p.args,toExpr p.left,mkConst h]
  return { p with code := ShareCommon.shareCommon' code, pending := 0 }

-- The threshold determines only where to split a successful check.
-- Every occurrence, including both sides of a shared application, still
-- runs at its original depth, local context and fuel.
private def threshold := 12000

private def join (op : Name) (a b : Piece) (cost : Nat) : MetaM (Lean.Expr × Nat) := do
  let work := cost - (a.gas-a.left) - (b.gas-b.left) + a.pending + b.pending
  let mut x := a
  let mut y := b
  if work > threshold then
    if a.pending ≥ b.pending then x ← a.seal else y ← b.seal
  let rest := work - (a.pending-x.pending) - (b.pending-y.pending)
  return (← mkAppM op #[x.code,y.code],rest)

private def pieces {E : Env} (v : Valid E) (valid : Lean.Expr) :
    Nat → Ctx → Oath.Term → Nat → MetaM Piece
  | 0, _, _, _ => throwError "synthesis depth exhausted"
  | d+1, Γ, t, gas => do
    let some (batch,left) := (synth E v (d+1) Γ t).run gas | throwError "failed synthesis"
    let cost := gas-left
    let whole := fun _ => do
      let code ← mkAppM ``Chunk.whole #[valid,toExpr (d+1),toExpr Γ,toExpr t]
      return (ShareCommon.shareCommon' code,cost)
    let (code,pending) ← if cost ≤ threshold then whole () else
      match t with
      | .app f x => do
        let some (a,k) := (synth E v d Γ f).run (gas-1) | throwError "invalid callee"
        let some (w,j) := (Oath.function E v a).run k | throwError "invalid function type"
        let .pi A _ := w.term | throwError "expected pi"
        let some (_,n) := (substituteMany A w.args).run j | throwError "invalid domain"
        join ``Chunk.app (← pieces v valid d Γ f (gas-1)) (← pieces v valid d Γ x n) cost
      | .lam A b => do
        let some (a,k) := (infer E v d Γ A).run (gas-1) | throwError "invalid binder"
        let some (_,n) := (Oath.sort E v a).run k | throwError "expected sort"
        join ``Chunk.lam (← pieces v valid d Γ A (gas-1)) (← pieces v valid d (A::Γ) b n) cost
      | _ => whole ()
    return ⟨code,gas,left,batch.term,batch.args,pending⟩

-- A reified DAG, including unused nodes. Refer to the expressions already
-- built for children instead of recursively expanding every new stack.
private def pushNode (a : Array Lean.Expr) : Node → Lean.Expr × Nat
  | .app i j => (mkApp2 (mkConst ``Oath.Term.app) a[i]! a[j]!, a.size-i + (a.size-j))
  | .pi i j => (mkApp2 (mkConst ``Oath.Term.pi) a[i]! a[j]!, a.size-i + (a.size-j))
  | .lam i j => (mkApp2 (mkConst ``Oath.Term.lam) a[i]! a[j]!, a.size-i + (a.size-j))
  | .glob i => (toExpr (Oath.Term.glob i),0)
  | .var i => (toExpr (Oath.Term.var i),0)
  | .univ i => (toExpr (Oath.Term.univ i),0)
  | .con c => (toExpr (Oath.Term.con c),0)

-- Partition by the lengths of the stack lookups, independently of
-- synthesis cost. The kernel checks each part by definitional equality.
private def tableProof (slots : Nat) (ns : Terms) : MetaM Lean.Expr := do
  let mut a := #[]
  let mut work := 0
  let mut part := []
  let mut start := 0
  let mut before ← mkListLit (mkConst ``Oath.Term) []
  let mut joined := none
  for node in ns do
    let (t,distance) := pushNode a node
    a := a.push t
    part := node :: part
    work := work + distance + 32
    if work ≥ 48000 || a.size == ns.length then
      let stack ← mkListLit (mkConst ``Oath.Term) a.toList.reverse
      let lhs := mkApp4 (mkConst ``readPart) (toExpr slots) (toExpr part.reverse) (toExpr start) before
      let rhs ← mkSome (← inferType stack) stack
      let h := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
      joined ← match joined with
        | none => pure (some h)
        | some g => pure (some (← mkAppM ``afterPart #[g,h]))
      before := stack
      start := a.size
      work := 0
      part := []
  let some all := joined | throwError "empty table"
  let proof ← mkAppM ``finishParts #[all,← mkEqRefl (toExpr true)]
  let ty ← mkEq (mkApp2 (mkConst ``table) (toExpr slots) (toExpr ns))
    (← mkSome (mkConst ``Oath.Term) a.back!)
  return mkConst (← mkAuxLemma [] ty proof)

def splitTheorem (data : Tables) (i : Nat) (prior : Lean.Expr) : MetaM Lean.Expr := do
  let some decl := data.1[i]? | throwError "no declaration at {i}"
  let w := witnesses data i
  let some proof := data.2[w]? | throwError "no witness at {i}"
  let some A := table i decl.statement | throwError "invalid statement at {i}"
  let some t := table i proof | throwError "invalid proof at {i}"
  let some (⟨E,h⟩,gas) := (checkDecls [] .start (data.1.take i) (data.2.take w)).run 2000000
    | throwError "invalid prefix at {i}"
  let v := h.valid .start
  -- Run the metered traversal before reifying any expanded subterm.
  let some (ty,k) := (infer E v maxDepth [] A).run (gas-1) | throwError "invalid type"
  let some (_,n) := (Oath.sort E v ty).run k | throwError "expected sort"
  let valid ← mkAppM ``validBindings #[prior]
  let p ← pieces v valid maxDepth [] t n
  let code ← mkAppM ``Split.mk #[toExpr A,toExpr t,toExpr i,toExpr proof,
    ← tableProof i proof,p.code]
  return ShareCommon.shareCommon' code

elab "graphSplit% " file:str slot:num " after " prior:ident : term => do
  let g ← readGraph file.getString
  let h ← Elab.Term.elabTerm prior none
  splitTheorem (Graph.statements g,Graph.proofs g) slot.getNat h

elab "moduleSplit% " file:str slot:num " after " prior:ident : term => do
  let h ← Elab.Term.elabTerm prior none
  splitTheorem (← readTables file.getString) slot.getNat h

scoped macro "chunkedStep " h:ident " using " terms:ident " at " gas:num : term =>
  `(nextStep $h (by decide) (by decide)
      (splitStep $terms (f := $gas)
        (by decide +kernel)
        (by rw [table_stack]; decide +kernel)
        (by decide +kernel)
        (by decide +kernel)
        (by decide +kernel)))

end Replay
