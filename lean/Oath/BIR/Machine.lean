import Std

/- The scalar part of Blood 0.0.22's BIR v31. No Oath syntax or symbolic
   expressions enter the transition function. Registers and slots inhabit
   separate address spaces. The decoder checks their types; in this fragment
   all stored values are nonnegative, with unit represented by zero and
   booleans by 0 and 1. Signed arithmetic uses the nonnegative i64 profile. -/
namespace Oath.BIR

inductive Ty where
  | unit | bool | u8 | u16 | u32 | u64 | i64
  deriving DecidableEq, Repr

def Ty.width : Ty → Nat
  | .unit => 0 | .bool => 1 | .u8 => 8 | .u16 => 16 | .u32 => 32
  | .u64 | .i64 => 64

def Ty.bits (t : Ty) := if t = .i64 then 63 else t.width

inductive Mode where
  | contract | frozen
  deriving DecidableEq, Repr

inductive Trap where
  | overflow | divisionByZero | requiresClause | ensuresClause
  deriving DecidableEq, Repr

inductive Loc where
  | reg (i : Nat) | slot (i : Nat)
  deriving DecidableEq, Repr

inductive Bin where
  | add | sub | mul | div | eq | lt | le | gt | ge
  deriving DecidableEq, Repr

abbrev Origin := Option Nat

inductive Instr where
  | const (dst : Nat) (type : Ty) (value : Nat)
  | copy (dst src : Loc) (take : Bool)
  | extend (dst src : Nat) (fromTy toTy : Ty)
  | binary (dst : Nat) (type : Ty) (op : Bin) (inferred : Bool) (x y : Nat) (site : Origin)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (kind : Trap) (site : Origin)
  deriving DecidableEq, Repr

-- Computed from the decoded blocks. Neither the step function nor the
-- execution relation uses this decomposition.
structure Plan where
  preheader : Nat
  header : Nat
  latch : Nat
  captures : List Nat
  fields : List (Nat × Bool) -- slot, true for Bool and false for Nat
  deriving DecidableEq, Repr

structure Program where
  name : List Nat
  params : List Ty
  result : Ty
  blocks : List (List Instr)
  loop : Option Plan
  deriving DecidableEq, Repr

structure Frame (α : Type) where
  block : Nat
  pc : Nat
  get : Loc → Option α

def start (p : Program) (inputs : Nat → α) : Frame α :=
  ⟨0,0,fun | .slot i => if i < p.params.length then some (inputs i) else none | _ => none⟩

def Frame.fetch (s : Frame α) (p : Program) : Option Instr := do
  let block ← p.blocks[s.block]?
  block[s.pc]?

def Frame.goto (s : Frame α) (b : Nat) : Frame α := {s with block := b, pc := 0}

def Frame.write (s : Frame α) (dst : Loc) (v : α) (kill : Option Loc := none) : Frame α :=
  ⟨s.block,s.pc+1,fun i => if i = dst then some v else if some i = kill then none else s.get i⟩

inductive Outcome where
  | normal (value : Nat)
  | denied
  | trap (kind : Trap) (site : Origin)
  | proofGap (site : Origin)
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
  | more (next : Frame Nat)
  | stop (result : Outcome)

def arithmetic (ty : Ty) (op : Bin) (inferred : Bool) (site : Origin)
    (a b : Nat) (k : Nat → Move) : Move :=
  let fail := fun t => Move.stop (if inferred then .proofGap site else .trap t site)
  match op with
  | .add => if a + b < 2 ^ ty.bits then k (a+b) else fail .overflow
  | .sub => if b ≤ a then k (a-b) else fail .overflow
  | .mul => if a * b < 2 ^ ty.bits then k (a*b) else fail .overflow
  | .div => if b = 0 then fail .divisionByZero else k (a/b)
  | .lt => k (decide (a < b)).toNat
  | .le => k (decide (a ≤ b)).toNat
  | .gt => k (decide (b < a)).toNat
  | .ge => k (decide (b ≤ a)).toNat
  | .eq => k (decide (a = b)).toNat

def step (p : Program) (mode : Mode) (depth : Nat) (s : Frame Nat) : Move :=
  match s.fetch p with
  | none => .stop .stuck
  | some (.const dst _ v) => .more (s.write (.reg dst) v)
  | some (.copy dst src take) =>
    match s.get src with
    | none => .stop .stuck
    | some v => .more (s.write dst v (if take then some src else none))
  | some (.extend dst src _ _) =>
    match s.get (.reg src) with
    | none => .stop .stuck
    | some v => .more (s.write (.reg dst) v)
  | some (.binary dst t op inferred a b site) =>
    match s.get (.reg a), s.get (.reg b) with
    | some x, some y => arithmetic t op inferred site x y fun n => .more (s.write (.reg dst) n)
    | _, _ => .stop .stuck
  | some (.jump b) => .more (s.goto b)
  | some (.branch c y n) =>
    match s.get (.reg c) with
    | some 1 => .more (s.goto y)
    | some 0 => .more (s.goto n)
    | _ => .stop .stuck
  | some (.ret r) =>
    match s.get (.reg r) with
    | some v => .stop (.normal v)
    | none => .stop .stuck
  | some (.trap k i) => .stop (terminal mode depth k i)

-- Execution has no gas parameter. A finite derivation includes the final
-- transition. Its existence precludes every infinite path from this state.
inductive Finishes (δ : Frame Nat → Move) : Frame Nat → Outcome → Prop where
  | stop : δ s = .stop o → Finishes δ s o
  | more : δ s = .more t → Finishes δ t o → Finishes δ s o

inductive Reaches (δ : Frame Nat → Move) (s : Frame Nat) : Frame Nat → Prop where
  | start : Reaches δ s s
  | more : Reaches δ s t → δ t = .more u → Reaches δ s u

def Diverges (δ : Frame Nat → Move) (s : Frame Nat) :=
  ∃ path : Nat → Frame Nat, path 0 = s ∧ ∀ n, δ (path n) = .more (path (n+1))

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
    Nat → Frame Nat → Option Outcome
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
