import Std

/- The pure integer, pair and local array fragment of Blood 0.0.23's BIR v31. No Oath syntax or symbolic
   expressions enter the transition function. Registers and slots inhabit
   separate address spaces. The decoder checks their types; in this fragment
   all stored values are nonnegative, with unit represented by zero and
   booleans by 0 and 1. Signed arithmetic uses the nonnegative i64 profile. -/
namespace Oath.BIR

inductive Ty where
  | unit | bool | u8 | u16 | u32 | u64 | i64 | pair
  | view (size : Option Nat) -- immutable u32 slice or fixed array
  | bytes (size : Nat) -- owned, local [u8; size]
  deriving DecidableEq, Repr

def Ty.width : Ty → Nat
  | .unit | .pair | .view _ | .bytes _ => 0 | .bool => 1 | .u8 => 8 | .u16 => 16 | .u32 => 32
  | .u64 | .i64 => 64

def Ty.bits (t : Ty) := if t = .i64 then 63 else t.width

inductive Mode where
  | contract | frozen
  deriving DecidableEq, Repr

inductive Trap where
  | overflow | divisionByZero | requiresClause | ensuresClause | bounds | shiftOutOfBounds
  deriving DecidableEq, Repr

inductive Loc where
  | reg (i : Nat) | slot (i : Nat)
  deriving DecidableEq, Repr

inductive Bin where
  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge
  | bitAnd | bitOr | shl | shr
  deriving DecidableEq, Repr

abbrev Origin := Option Nat

inductive Bounds where
  | checked | proved | indexMax (maximum : Nat)
  deriving DecidableEq, Repr

-- Only Library frames can contain these operations. The Report decoder,
-- machine and symbolic walkers refuse them.
inductive Access where
  | length (dst slot : Nat)
  | index (dst slot reg : Nat) (bounds : Bounds) (site : Origin)
  | trunc (dst src : Nat)
  | call (dst id a b : Nat) (site : Origin)
  deriving DecidableEq, Repr

inductive Memory where
  | fill (dst size src : Nat)
  | load (dst slot index : Nat) (bounds : Bounds) (site : Origin)
  | store (slot index src : Nat) (bounds : Bounds) (site : Origin)
  deriving DecidableEq, Repr

inductive Instr where
  | const (dst : Nat) (type : Ty) (value : Nat)
  | copy (dst src : Loc) (take : Bool)
  | extend (dst src : Nat) (fromTy toTy : Ty)
  | trunc (dst src : Nat) (fromTy toTy : Ty)
  | toSigned (dst src : Nat) (site : Origin)
  | binary (dst : Nat) (type : Ty) (op : Bin) (inferred : Bool) (x y : Nat) (site : Origin)
  | tuple (dst x y : Nat)
  | project (dst slot : Nat) (high : Bool)
  | call (dst callee arg : Nat) (site : Origin)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (kind : Trap) (site : Origin)
  | access (op : Access)
  | memory (op : Memory)
  deriving DecidableEq, Repr

inductive FieldTy where
  | num | bit | bytes (size : Nat)
  deriving DecidableEq, Repr

def Ty.field : Ty → FieldTy
  | .bool => .bit
  | .bytes n => .bytes n
  | _ => .num

-- Computed from the decoded blocks. Neither the step function nor the
-- execution relation uses this decomposition.
structure Plan where
  preheader : Nat
  header : Nat
  latch : Nat
  captures : List Nat
  fields : List (Nat × FieldTy)
  deriving DecidableEq, Repr

structure Function where
  params : List Ty
  result : Ty
  blocks : List (List Instr)
  deriving DecidableEq, Repr

structure Program where
  name : List Nat
  params : List Ty
  result : Ty
  blocks : List (List Instr)
  plans : List Plan
  callees : List Function
  recursive : Option Nat
  deriving DecidableEq, Repr

def Program.loop (p : Program) := p.plans.head?

def Program.owned (p : Program) := p.blocks.any fun b => b.any fun
  | .memory _ => true
  | _ => false

def Program.anyInstruction (p : Program) (pred : Instr → Bool) :=
  p.blocks.any (·.any pred) || p.callees.any fun f => f.blocks.any (·.any pred)

def Program.wide (p : Program) := p.anyInstruction fun
  | .const _ _ n => 64 < n
  | _ => false

def Program.wordOps (p : Program) := p.anyInstruction fun
  | .trunc .. | .toSigned .. => true
  | .binary _ _ op .. => (op matches .bitAnd | .bitOr | .shl | .shr)
  | _ => false

def Program.lookup (p : Program) : Nat → Option Function
  | 0 => some ⟨p.params,p.result,p.blocks⟩
  | i+1 => p.callees[i]?

structure Frame (α : Type) where
  block : Nat
  pc : Nat
  get : Loc → Option α

def initial (p : Program) (inputs : Nat → α) : Frame α :=
  ⟨0,0,fun | .slot i => if i < p.params.length then some (inputs i) else none | _ => none⟩

def Frame.fetch (s : Frame α) (p : Program) (id : Nat := 0) : Option Instr := do
  let f ← p.lookup id
  let block ← f.blocks[s.block]?
  block[s.pc]?

def Frame.goto (s : Frame α) (b : Nat) : Frame α := {s with block := b, pc := 0}

def Frame.write (s : Frame α) (dst : Loc) (v : α) (kill : Option Loc := none) : Frame α :=
  ⟨s.block,s.pc+1,fun i => if i = dst then some v else if some i = kill then none else s.get i⟩

inductive Value where
  | word (n : Nat)
  | pair (a b : Nat)
  | bytes (size : Nat) (contents : Nat → Nat)

-- A write changes a single observation. No equality of functions is
-- required to express either the hit law or the frame property.
def storeByte (a : Nat → Nat) (i v : Nat) := fun j => if j = i then v else a j

theorem load_store_same (a : Nat → Nat) (i v : Nat) : storeByte a i v i = v :=
  ite_eq_left rfl

theorem load_store_other (a : Nat → Nat) (i v j : Nat) (h : j ≠ i) :
    storeByte a i v j = a j := ite_eq_right h

-- A saved frame still points at the call instruction. Returning writes
-- exactly one destination and advances that frame to its successor.
structure Saved (α : Type) where
  id : Nat
  frame : Frame α
  dst : Nat

structure Stack (α : Type) where
  id : Nat
  frame : Frame α
  saved : List (Saved α)

def Stack.top (f : Frame α) : Stack α := ⟨0,f,[]⟩

def Stack.write (s : Stack α) (d : Loc) (v : α) (kill : Option Loc := none) :=
  {s with frame := s.frame.write d v kill}

def Stack.goto (s : Stack α) (b : Nat) := {s with frame := s.frame.goto b}

def argument (v : α) : Frame α :=
  ⟨0,0,fun | .slot 0 => some v | _ => none⟩

def Stack.enter (s : Stack α) (d callee : Nat) (v : α) : Stack α :=
  ⟨callee,argument v,⟨s.id,s.frame,d⟩ :: s.saved⟩

def Saved.resume (caller : Saved α) (rest : List (Saved α)) (v : α) : Stack α :=
  ⟨caller.id,caller.frame.write (.reg caller.dst) v,rest⟩

abbrev State := Stack Value

def start (p : Program) (x : Nat → Nat) : State :=
  .top (initial p fun i => Value.word (x i))

inductive Outcome where
  | normal (value : Nat)
  | denied
  | trap (kind : Trap) (site : Origin)
  | proofGap (site : Origin)
  | outsideProfile (site : Origin)
  | stuck
  deriving DecidableEq, Repr

-- Only an outermost *terminator* may deny admission. Arithmetic traps
-- (also during a requirement) never go through this rule.
def terminal (mode : Mode) (depth : Nat) (kind : Trap) (site : Origin) : Outcome :=
  if mode = .contract ∧ depth = 0 ∧ kind = .requiresClause then .denied else .trap kind site

theorem denied_iff :
    terminal mode depth kind site = .denied ↔
      mode = .contract ∧ depth = 0 ∧ kind = .requiresClause := by
  unfold terminal
  split <;> simp_all

inductive Move where
  | more (next : State)
  | stop (result : Outcome)

def arithmetic (ty : Ty) (op : Bin) (inferred : Bool) (site : Origin)
    (a b : Nat) (k : Nat → Move) : Move :=
  let fail := fun t => Move.stop (if inferred then .proofGap site else .trap t site)
  match op with
  | .add => if a + b < 2 ^ ty.bits then k (a+b) else fail .overflow
  | .sub =>
    if ty = .i64 then
      if b ≤ a ∧ a-b < 2^63 then k (a-b) else .stop (.outsideProfile site)
    else if b ≤ a then k (a-b) else fail .overflow
  | .mul => if a * b < 2 ^ ty.bits then k (a*b) else fail .overflow
  | .div => if b = 0 then fail .divisionByZero else k (a/b)
  | .rem => if b = 0 then fail .divisionByZero else k (a%b)
  | .bitAnd => k ((a &&& b) % 2^ty.width)
  | .bitOr => k ((a ||| b) % 2^ty.width)
  | .shl => if b < ty.width then k ((a <<< b) % 2^ty.width) else fail .shiftOutOfBounds
  | .shr => if b < ty.width then k (a >>> b) else fail .shiftOutOfBounds
  | .lt => k (decide (a < b)).toNat
  | .le => k (decide (a ≤ b)).toNat
  | .gt => k (decide (b < a)).toNat
  | .ge => k (decide (b ≤ a)).toNat
  | .eq => k (decide (a = b)).toNat
  | .ne => k (!decide (a = b)).toNat

def leave (saved : List (Saved Value)) (v : Value) : Move :=
  match saved with
  | caller :: rest => .more (caller.resume rest v)
  | [] => match v with | .word n => .stop (.normal n) | _ => .stop .stuck

-- The evaluator checks the compiler-supplied maximum before checking
-- the real extent. Violating an asserted fact never certifies a trap.
def atIndex (size i : Nat) (b : Bounds) (site : Origin) (next : Move) : Move :=
  let allowed := match b with | .indexMax m => decide (i ≤ m) | _ => true
  if !allowed then .stop (.proofGap site)
  else if i < size then next
  else if b = .proved then .stop (.proofGap site) else .stop (.trap .bounds site)

def memoryStep (s : State) : Memory → Move
  | .fill d n src =>
    match s.frame.get (.reg src) with
    | some (.word v) => .more (s.write (.reg d) (.bytes n (fun _ => v)))
    | _ => .stop .stuck
  | .load d slot index b site =>
    match s.frame.get (.slot slot), s.frame.get (.reg index) with
    | some (.bytes n a), some (.word i) =>
      atIndex n i b site (.more (s.write (.reg d) (.word (a i))))
    | _, _ => .stop .stuck
  | .store slot index src b site =>
    match s.frame.get (.slot slot), s.frame.get (.reg index), s.frame.get (.reg src) with
    | some (.bytes n a), some (.word i), some (.word v) =>
      atIndex n i b site (.more (s.write (.slot slot) (.bytes n (storeByte a i v))))
    | _, _, _ => .stop .stuck

def step (p : Program) (mode : Mode) (depth : Nat) (s : State) : Move :=
  match s.frame.fetch p s.id with
  | none | some (.access _) => .stop .stuck
  | some (.memory op) => memoryStep s op
  | some (.const dst _ v) => .more (s.write (.reg dst) (.word v))
  | some (.copy dst src take) =>
    match s.frame.get src with
    | none => .stop .stuck
    | some v => .more (s.write dst v (if take then some src else none))
  | some (.extend dst src _ _) =>
    match s.frame.get (.reg src) with
    | none => .stop .stuck
    | some v => .more (s.write (.reg dst) v)
  | some (.trunc dst src _ t) =>
    match s.frame.get (.reg src) with
    | some (.word v) => .more (s.write (.reg dst) (.word (v % 2^t.width)))
    | _ => .stop .stuck
  | some (.toSigned dst src site) =>
    match s.frame.get (.reg src) with
    | some (.word v) =>
      if v < 2^63 then .more (s.write (.reg dst) (.word v)) else .stop (.outsideProfile site)
    | _ => .stop .stuck
  | some (.binary dst t op inferred a b site) =>
    match s.frame.get (.reg a), s.frame.get (.reg b) with
    | some (.word x), some (.word y) =>
      arithmetic t op inferred site x y fun n => .more (s.write (.reg dst) (.word n))
    | _, _ => .stop .stuck
  | some (.tuple d i j) =>
    match s.frame.get (.reg i), s.frame.get (.reg j) with
    | some (.word a), some (.word b) => .more (s.write (.reg d) (.pair a b))
    | _, _ => .stop .stuck
  | some (.project d slot high) =>
    match s.frame.get (.slot slot) with
    | some (.pair a b) => .more (s.write (.reg d) (.word (if high then b else a)))
    | _ => .stop .stuck
  | some (.call d callee arg _) =>
    match s.frame.get (.reg arg) with
    | some (.word v) => .more (s.enter d callee (.word v))
    | _ => .stop .stuck
  | some (.jump b) => .more (s.goto b)
  | some (.branch c y n) =>
    match s.frame.get (.reg c) with
    | some (.word 1) => .more (s.goto y)
    | some (.word 0) => .more (s.goto n)
    | _ => .stop .stuck
  | some (.ret r) =>
    match s.frame.get (.reg r) with
    | some v => leave s.saved v
    | none => .stop .stuck
  | some (.trap k i) => .stop (terminal mode (depth + s.saved.length) k i)

-- Execution has no gas parameter. A finite derivation includes the final
-- transition. Its existence precludes every infinite path from this state.
inductive Finishes (δ : State → Move) : State → Outcome → Prop where
  | stop : δ s = .stop o → Finishes δ s o
  | more : δ s = .more t → Finishes δ t o → Finishes δ s o

inductive Reaches (δ : State → Move) (s : State) : State → Prop where
  | start : Reaches δ s s
  | more : Reaches δ s t → δ t = .more u → Reaches δ s u

def Diverges (δ : State → Move) (s : State) :=
  ∃ path : Nat → State, path 0 = s ∧ ∀ n, δ (path n) = .more (path (n+1))

/-- From any reachable frame an execution either produces the specified
    result immediately or advances with a finite derivation of that result.
    In particular, a normal or denied run cannot get stuck in the middle. -/
theorem Finishes.progress (h : Finishes δ s o) (path : Reaches δ s t) :
    δ t = .stop o ∨ ∃ u, δ t = .more u ∧ Finishes δ u o := by
  have tail : Finishes δ t o := by
    induction path with
    | start => exact h
    | more _ e ih =>
      cases ih with
      | stop a => rw [e] at a; contradiction
      | more b g => rw [e] at b; cases b; exact g
  cases tail with
  | stop e => exact .inl e
  | more e g => exact .inr ⟨_,e,g⟩

theorem Finishes.deterministic (h : Finishes δ s a) (g : Finishes δ s b) : a = b := by
  induction h with
  | stop e => cases g <;> simp_all
  | more e _ ih =>
    cases g with
    | stop f => rw [e] at f; contradiction
    | more f t =>
      rw [e] at f
      cases f
      exact ih t

theorem Finishes.terminates (h : Finishes δ s a) : ¬ Diverges δ s := by
  induction h with
  | stop e =>
    rintro ⟨p,rfl,t⟩
    rw [t] at e
    contradiction
  | more e _ ih =>
    rintro ⟨p,rfl,t⟩
    exact ih ⟨fun i => p (i+1), Move.more.inj ((t 0).symm.trans e),fun i => t (i+1)⟩

def Executes (p : Program) (mode : Mode) (x : Nat → Nat) (o : Outcome) :=
  Finishes (step p mode 0) (start p x) o

-- A bounded observer for concrete checks. Exhausting it produces no
-- evidence. The execution relation and the simulation use no step bound.
def runSteps (p : Program) (mode : Mode) (depth : Nat) :
    Nat → State → Option Outcome
  | 0, _ => none
  | n+1, s =>
    match step p mode depth s with
    | .stop o => some o
    | .more t => runSteps p mode depth n t

theorem runSteps_sound (h : runSteps p mode depth n s = some o) :
    Finishes (step p mode depth) s o := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [runSteps] at h
    split at h
    · cases h; exact .stop ‹_›
    · exact .more ‹_› (ih h)

end Oath.BIR
