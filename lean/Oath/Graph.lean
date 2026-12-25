import Oath.Relocation
import Oath.Segments

/- A graph contains syntax and edges only. Each module numbers the slots
   of its own dependency closure first. The consumer fixes the whole graph;
   the last module must reach every module in the exact supplied order. -/
namespace Oath

structure Segment where
  deps : List Nat
  spec : Module
  proofs : List Terms
  deriving Repr, DecidableEq, Inhabited

abbrev Graph := List Segment

namespace Graph

def maxModules := 32
def maxEdges := 128
def maxImportDepth := 16
def maxDeclarations := 4096
def maxNodes := 262144
def maxFuel := 16000000
def allowance (gas : Nat) := min gas 2000000

structure Scope where
  imports : List Nat
  depth : Nat
  deriving Inhabited

def fromDep (prior : List Scope) (d : Nat) : List Nat :=
  match prior[d]? with
  | none => []
  | some s => s.imports ++ [d]

/-- First occurrence, left to right. Permuting two direct imports can
    change the order even when their transitive closures are identical. -/
def next (prior : List Scope) (deps : List Nat) : Scope :=
  ⟨(deps.flatMap (fromDep prior)).eraseDups,
   1 + deps.foldl (fun h d => max h (prior[d]?.getD default).depth) 0⟩

def add (prior : List Scope) (p : Segment) := prior ++ [next prior p.deps]

def history (g : Graph) := g.foldl add []

def topology (g : Graph) : Bool :=
  !g.isEmpty && g.length ≤ maxModules && (g.map (·.deps.length)).sum ≤ maxEdges &&
  g.zipIdx.all (fun (p,i) => decide p.deps.Nodup && p.deps.all (· < i)) &&
  let scopes := history g
  scopes.all (·.depth ≤ maxImportDepth) &&
    scopes.getLast?.any (fun s => s.imports == List.range (g.length-1))

def nodes (p : Segment) :=
  (p.spec.map fun d => d.statement.length + (d.definition.getD []).length).sum +
    (p.proofs.map List.length).sum

-- Check the serialized live frontier before expanding any table. Blood's
-- fixed signature takes 180 arena nodes. Lean uses immutable terms for
-- synthesis and conversion, so its scratch space has a different cost.
private def live : Nat → Module → List Terms → Option Nat
  | n, [], [] => some n
  | n, d :: ds, ps => do
    let m := n + d.statement.length
    match d.definition, ps with
    | some t, _ =>
      guard (m + t.length ≤ 65536)
      live (m + t.length) ds ps
    | none, t :: ts =>
      guard (m + t.length ≤ 65536)
      live m ds ts
    | none, [] => none
  | _, [], _ => none

def admissible (g : Graph) : Bool :=
  topology g && (g.map (·.spec.length)).sum ≤ maxDeclarations &&
  g.all (fun p => bounded p.spec p.proofs) && (g.map nodes).sum ≤ maxNodes &&
  decide (g.map (fun p => (p.deps,p.spec))).Nodup &&
  (g.foldlM (fun n p => live n p.spec p.proofs) 180).isSome

def start (g : Graph) (i : Nat) := ((g.take i).map (·.spec.length)).sum

def addresses (g : Graph) (i : Nat) :=
  List.range' (start g i) ((g[i]?.map (·.spec.length)).getD 0)

structure Block where
  part : Segment
  base : Nat
  slots : Array Nat
  deriving DecidableEq

def layout (g : Graph) : List Block :=
  let scopes := history g
  g.mapIdx fun i p =>
    ⟨p,start g i,((scopes[i]?.getD default).imports.flatMap (addresses g)).toArray⟩

namespace Block

/-- Before the local suffix, only imported addresses are reachable.
    A self or forward index in the suffix maps beyond the current prefix. -/
def slot (b : Block) (i : Nat) := b.slots[i]?.getD (b.base + (i - b.slots.size))

def statements (b : Block) := b.part.spec.map (Declaration.reloc b.slot)
def proofs (b : Block) := b.part.proofs.map (List.map (Node.reloc b.slot))

def ready (b : Block) (n : Nat) := b.base == n && b.slots.all (· < n)

theorem suffix (b : Block) (k : Nat) : b.slot (b.slots.size+k) = b.base+k := by
  simp [slot]

theorem bounds {b : Block} (h : b.ready n = true) (k i : Nat) :
    b.slot i < n+k ↔ i < b.slots.size+k := by
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp h
  have base := eq_of_beq eq
  by_cases lt : i < b.slots.size
  · have below : b.slots[i] < n := of_decide_eq_true (Array.all_eq_true.mp ok _ lt)
    rw [slot,Array.getElem?_eq_getElem lt,Option.getD_some]
    omega
  · have e := b.suffix (i-b.slots.size)
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at e
    omega

end Block

def statements (g : Graph) := (layout g).flatMap Block.statements
def proofs (g : Graph) := (layout g).flatMap Block.proofs

end Graph

namespace Segments
open Graph

/-- Relocate a locally derived segment after any checked prefix that
    contains its dependencies with exactly the specified binding images. -/
theorem chainRelocated {b : Block} (a : Derives [] m ps E)
    (d : Derives D b.part.spec b.part.proofs F) (e : Embedding b.slot D E)
    (src : D.length = b.slots.size) (dst : E.length = b.base) :
    ∃ G, Derives [] (m ++ b.statements) (ps ++ b.proofs) G ∧ Valid G ∧ Embedding b.slot F G := by
  obtain ⟨G,t,w⟩ := d.relocate e (by intro k; rw [src,dst,b.suffix])
  exact ⟨G,append a t,t.valid (a.valid .start),w⟩

/-- A successful segment returns its actual remaining allowance. Shared
    dependencies are checked once; a proof cannot spill into a neighbor. -/
def remainingGraph {E : Env} (v : Valid E) : List Block → Nat → Option Nat
  | [], gas => some gas
  | b :: bs, gas =>
    if b.ready E.length then
      match (checkDecls E v b.statements b.proofs).run (allowance gas) with
      | none => none
      | some (⟨_,d⟩,left) =>
        if left ≤ allowance gas then remainingGraph (d.valid v) bs (gas - allowance gas + left)
        else none
    else none

/-- Compose an actual module run (possibly split further by `chain`) with
    the rest of the graph, at the exact environment and remaining fuel. -/
theorem chainGraph {E : Env} {v : Valid E} {b : Block} {bs : List Block}
    (ready : b.ready E.length = true)
    (h : remaining v b.statements b.proofs (allowance gas) = some left)
    (le : left ≤ allowance gas)
    (tail : remainingGraph (validAfter h) bs (gas - allowance gas + left) = some k) :
    remainingGraph v (b :: bs) gas = some k := by
  obtain ⟨⟨⟨F,d⟩,l⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  replace tail : ∀ w : Valid (extend E b.statements b.proofs),
      remainingGraph w bs (gas - allowance gas + l) = some k := fun _ => tail
  rw [result d] at tail
  simp only [remainingGraph,ready,↓reduceIte,ok,le]
  exact tail (d.valid v)

/-- Reuse an existing segmented kernel reduction when its entire cost
    fits the smaller module allowance. Each boundary must match both
    streams after relocation, down to the last proof node. -/
abbrev ThroughBlocks (bs : List Block) (n gas : Nat) :=
  remaining .start ((bs.take n).flatMap Block.statements)
    ((bs.take n).flatMap Block.proofs) 2000000 = some gas

theorem afterBlock {bs : List Block} {i gas left k : Nat}
    (h : ThroughBlocks bs i gas) (g : ThroughBlocks bs (i+1) left)
    (lt : i < bs.length) (ok : bs[i].ready ((bs.take i).flatMap Block.statements).length = true)
    (cap : gas ≤ 2000000) (le : left ≤ gas)
    (tail : remainingGraph (validAfter g) (bs.drop (i+1)) left = some k) :
    remainingGraph (validAfter h) (bs.drop i) gas = some k := by
  replace tail : ∀ w : Valid (extend [] ((bs.take (i+1)).flatMap Block.statements)
      ((bs.take (i+1)).flatMap Block.proofs)), remainingGraph w (bs.drop (i+1)) left = some k :=
    fun _ => tail
  unfold ThroughBlocks at g
  simp only [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_singleton] at g
  have step := (resume h).mp g (validAfter h)
  have prev := derivesAfter h
  have ext : extend [] ((bs.take (i+1)).flatMap Block.statements)
      ((bs.take (i+1)).flatMap Block.proofs) =
      extend (extend [] ((bs.take i).flatMap Block.statements) ((bs.take i).flatMap Block.proofs))
        bs[i].statements bs[i].proofs := by
    simp only [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_singleton]
    exact result (append prev (derivesAfter step))
  rw [ext] at tail
  have gasEq : allowance gas = gas := Nat.min_eq_left cap
  rw [List.drop_eq_getElem_cons lt]
  refine chainGraph (left := left) ?_ (by rwa [gasEq]) (by rwa [gasEq]) ?_
  · simpa only [prev.counts.1,List.length_nil,Nat.zero_add] using ok
  · rw [show gas - allowance gas + left = left by omega]
    exact tail (validAfter step)

theorem graphResult {E : Env} {v : Valid E} {bs : List Block}
    (h : remainingGraph v bs gas = some k) :
    k ≤ gas ∧ (∀ b ∈ bs, LocalTables b.slots.size b.part.spec b.part.proofs) ∧
      ∃ F, Derives E (bs.flatMap Block.statements) (bs.flatMap Block.proofs) F := by
  induction bs generalizing E gas with
  | nil =>
    have eq : gas = k := Option.some.inj h
    exact ⟨by omega,by simp,E,.done⟩
  | cons b bs ih =>
    rw [remainingGraph] at h
    split at h
    · rename_i ready
      split at h
      · contradiction
      rename_i F d l _
      split at h
      · obtain ⟨le,scope,G,t⟩ := ih h
        have first := LocalTables.reflect (Block.bounds ready) d.tables
        have := Nat.min_le_left gas 2000000
        unfold allowance at *
        exact ⟨by omega,List.forall_mem_cons.mpr ⟨first,scope⟩,G,append d t⟩
      · contradiction
    · contradiction

end Segments

theorem Derives.prefixOf (h : Derives E m ps F) : Prefix E F := by
  induction h with
  | done => exact fun _ _ e => e
  | defn _ _ _ _ _ ih | thm _ _ _ _ _ ih =>
    intro i b get
    apply ih
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]

private theorem Prefix.last (h : Prefix (E ++ [b]) F) : F[E.length]? = some b :=
  h (by simp)

theorem Derives.binding {i : Nat} (h : Derives E m ps F) (get : m[i]? = some d) :
    ∃ b, F[E.length+i]? = some b ∧ b.transparent = d.definition.isSome ∧
      table (E.length+i) d.statement = some b.ty ∧
      ∀ body, d.definition = some body → table (E.length+i) body = some b.body := by
  induction h generalizing i with
  | done => contradiction
  | defn k a t _ next ih | thm k a t _ next ih =>
    cases i with
    | zero =>
      simp at get
      subst d
      refine ⟨_,next.prefixOf.last,?_⟩
      simp [k,a,t]
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using ih (i := i) get

theorem Derives.transparency {i : Nat} (h : Derives E m ps F) (get : m[i]? = some d) :
    ∃ b, F[E.length+i]? = some b ∧ b.transparent = d.definition.isSome := by
  obtain ⟨b,e,flag,_⟩ := h.binding get
  exact ⟨b,e,flag⟩

def checkGraph (fuel : Nat) (g : Graph) : Bool :=
  fuel ≤ Graph.maxFuel && Graph.admissible g &&
  (Segments.remainingGraph .start (Graph.layout g) fuel).isSome

def GraphDerivable (g : Graph) :=
  Graph.admissible g = true ∧
  (∀ b ∈ Graph.layout g, LocalTables b.slots.size b.part.spec b.part.proofs) ∧
  ∃ E, Valid E ∧ Derives [] (Graph.statements g) (Graph.proofs g) E

theorem checkGraph_sound (fuel : Nat) (g : Graph) (h : checkGraph fuel g = true) :
    GraphDerivable g := by
  obtain ⟨bounds,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,scope,E,t⟩ := Segments.graphResult run
  exact ⟨(Bool.and_eq_true_iff.mp bounds).2,scope,E,t.valid .start,t⟩

theorem checkGraph_zero (g : Graph) : checkGraph 0 g = false := by
  cases g with
  | nil => rfl
  | cons p g =>
    cases p with
    | mk deps m ps =>
      cases m with
      | nil => simp [checkGraph,Graph.admissible,bounded]
      | cons =>
        refine Bool.and_eq_false_iff.mpr (.inr ?_)
        simp only [Graph.layout,List.mapIdx_cons,Segments.remainingGraph]
        split <;> rfl

end Oath
