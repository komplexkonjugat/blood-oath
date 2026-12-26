import Oath.BIR.Machine

/- The decoder enumerates incoming paths with ownership facts. For a
   cycle, independently check the candidate cut by eliminating sinks.
   This also computes upward-exposed reads, including reads on exits. -/
namespace Oath.BIR.CFG

def successors (ops : List Instr) : List Nat :=
  match ops.getLast? with
  | some (.jump j) => [j]
  | some (.branch _ y n) => [y,n]
  | _ => []

private structure Facts where
  live : List Nat
  returns : Bool
  viaLatch : Bool

private def before : Instr → List Nat → List Nat
  | .copy (.slot i) _ _, live => live.erase i
  | .copy _ (.slot i) _, live => live.insert i
  | .access (.length _ i), live | .access (.index _ i ..), live => live.insert i
  | _, live => live

private def writes : Instr → Option Nat
  | .copy (.slot i) _ _ | .copy _ (.slot i) true => some i
  | _ => none

-- A block can be discharged only after all of its remaining successors.
-- viaLatch counts paths which do not enter the header from a predecessor.
private def gather (header latch : Nat) (blocks : List (List Instr)) :
    Nat → List Nat → List (Nat × Facts) → Option (List (Nat × Facts))
  | _, [], done => some done
  | 0, _ :: _, _ => none
  | fuel+1, todo, done => do
    let edges := fun i => if i = latch then [] else successors (blocks[i]?.getD [])
    let some i := todo.find? (fun i => (edges i).all fun j => (done.lookup j).isSome)
      | none
    let ops ← blocks[i]?
    let tails ← (edges i).mapM fun j => do return (j,← done.lookup j)
    let live := (tails.flatMap fun t => t.2.live).eraseDups
    let ret := ops.getLast?.any (fun | .ret _ => true | _ => false)
    let info : Facts := ⟨ops.foldr before live,ret || tails.any (·.2.returns),
      i == latch || tails.any (fun (j,t) => j != header && t.viaLatch)⟩
    gather header latch blocks fuel (todo.erase i) ((i,info)::done)

def validate (blocks : List (List Instr)) (slots : List Ty) (args : Nat)
    (back : List (Nat × Nat)) : Option (Option Plan) := do
  if back.isEmpty then return none
  let [(latch,header)] := back | none
  guard (header ≠ 0 ∧ header ≠ latch)
  let preds := blocks.zipIdx.filterMap fun (b,i) =>
    if header ∈ successors b && i != latch then some i else none
  let [pre] := preds | none
  guard ((← blocks[pre]?).getLast? = some (.jump header))
  guard ((← blocks[latch]?).getLast? = some (.jump header))
  let facts ← gather header latch blocks blocks.length (List.range blocks.length) []
  let entry ← facts.lookup 0
  let head ← facts.lookup header
  guard (!entry.viaLatch && head.viaLatch && head.returns)
  let changed := blocks.flatten.filterMap writes
  let needed := slots.zipIdx.filter fun (_,i) => i ∈ head.live
  let (fixed,cells) := needed.partition fun (_,i) => i < args && i ∉ changed
  return some ⟨pre,header,latch,fixed.map Prod.snd,cells.map fun (t,i) => (i,t == .bool)⟩

end Oath.BIR.CFG
