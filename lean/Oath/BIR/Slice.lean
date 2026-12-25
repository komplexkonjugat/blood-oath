import Oath.BIR.Machine

/- The Library entry owns no heap cells. A borrowed parameter denotes the
   contents of its view (starting at the caller's offset); only SliceLen and
   indexed loads can observe it. The decoder rules out writes, takes,
   escapes and overlapping mutable loans. Numeric slots cannot hold views.

   Every scalar leaf runs on the ordinary Report machine. A suspended
   Library frame records which definition was selected, not its position in
   the envelope. A denial becomes a trap at the *caller's* site. -/
namespace Oath.BIR.Slice

abbrev Views := Nat → List Nat

structure Image where
  main : Program
  leaves : List (Nat × Program)
  deriving DecidableEq, Repr

inductive ReadResult where
  | word (n : Nat)
  | badMaximum | badProof | outOfBounds
  deriving DecidableEq, Repr

def permits (i : Nat) : Bounds → Bool
  | .indexMax m => decide (i ≤ m)
  | _ => true

def load (xs : List Nat) (i : Nat) (b : Bounds) : ReadResult :=
  if permits i b then
    match xs[i]? with
    | some n => .word n
    | none => if b = .proved then .badProof else .outOfBounds
  else .badMaximum

theorem load_word :
    load xs i b = .word n ↔ permits i b = true ∧ xs[i]? = some n := by
  unfold load
  split <;> simp [*]
  split <;> simp_all
  split <;> nofun

theorem maximum_first (bad : m < i) (xs : List Nat) :
    load xs i (.indexMax m) = .badMaximum := by
  simp [load,permits,Nat.not_le.mpr bad]

def narrow (n : Nat) := n % 2^32

theorem narrow_iff : narrow n = n ↔ n < 2^32 := by
  refine ⟨fun h => ?_, Nat.mod_eq_of_lt⟩
  exact h ▸ (show narrow n < 2^32 from Nat.mod_lt _ (by decide))

def args (a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _ => 0

-- The top saved record is the boundary between the two machines. Its id
-- selects the standalone definition, whose own entry is numbered zero.
def suspend (caller : Saved Value) (s : State) : State :=
  {s with saved := caller :: s.saved}

def blame (p : Program) (caller : Saved Value) : Origin :=
  match caller.frame.fetch p with
  | some (.access (.call _ _ _ _ site)) => site
  | _ => none

def resume (p : Program) (caller : Saved Value) : Move → Move
  | .more t => .more (suspend caller t)
  | .stop (.normal n) => .more (.top (caller.frame.write (.reg caller.dst) (.word n)))
  | .stop .denied => .stop (.trap .requiresClause (blame p caller))
  | .stop o => .stop o

def access (p : Image) (xs : Views) (f : Frame Value) : Access → Move
  | .length d slot => .more (.top (f.write (.reg d) (.word (xs slot).length)))
  | .index d slot i b site =>
    match f.get (.reg i) with
    | some (.word j) =>
      match load (xs slot) j b with
      | .word n => .more (.top (f.write (.reg d) (.word n)))
      | .badMaximum | .badProof => .stop (.proofGap site)
      | .outOfBounds => .stop (.trap .bounds site)
    | _ => .stop .stuck
  | .trunc d i =>
    match f.get (.reg i) with
    | some (.word n) => .more (.top (f.write (.reg d) (.word (narrow n))))
    | _ => .stop .stuck
  | .call d id i j _ =>
    match p.leaves.lookup id, f.get (.reg i), f.get (.reg j) with
    | some q, some (.word a), some (.word b) =>
      .more (suspend ⟨id,f,d⟩ (start q (args a b)))
    | _, _, _ => .stop .stuck

def step (p : Image) (xs : Views) (s : State) : Move :=
  match s.saved with
  | [] =>
    match s.frame.fetch p.main with
    | some (.access a) => access p xs s.frame a
    | _ => BIR.step p.main .frozen 0 s
  | caller :: rest =>
    match p.leaves.lookup caller.id with
    | none => .stop .stuck
    | some q => resume p.main caller (BIR.step q .contract 0 {s with saved := rest})

theorem leaf_step (h : p.leaves.lookup caller.id = some q) (s : State) :
    step p xs (suspend caller s) = resume p.main caller (BIR.step q .contract 0 s) := by
  simp only [step,suspend,h]

theorem return_to_caller (h : p.leaves.lookup caller.id = some q)
    (fin : Finishes (BIR.step q .contract 0) s (.normal n))
    (next : Finishes (step p xs) (.top (caller.frame.write (.reg caller.dst) (.word n))) o) :
    Finishes (step p xs) (suspend caller s) o := by
  generalize e : Outcome.normal n = result at fin
  induction fin with
  | stop m => exact .more (by rw [leaf_step h,m,← e]; rfl) next
  | more m _ ih => exact .more (by rw [leaf_step h,m]; rfl) (ih e)

theorem denial_blames_caller (h : p.leaves.lookup caller.id = some q)
    (fin : Finishes (BIR.step q .contract 0) s .denied) :
    Finishes (step p xs) (suspend caller s) (.trap .requiresClause (blame p.main caller)) := by
  generalize e : Outcome.denied = result at fin
  induction fin with
  | stop m => exact .stop (by rw [leaf_step h,m,← e]; rfl)
  | more m _ ih => exact .more (by rw [leaf_step h,m]; rfl) (ih e)

def Executes (p : Image) (xs : Views) (x : Nat → Nat) (o : Outcome) :=
  Finishes (step p xs) (start p.main x) o

def Completes (p : Image) (xs : Views) (x : Nat → Nat) (o : Outcome) :=
  Executes p xs x o ∧ ¬ Diverges (step p xs) (start p.main x) ∧
    ∀ z, Executes p xs x z → z = o

theorem completes (h : Executes p xs x o) : Completes p xs x o :=
  ⟨h,Finishes.terminates h,fun _ e => Finishes.deterministic e h⟩

def observe (p : Image) (xs : Views) : Nat → State → Option Outcome
  | 0, _ => none
  | k+1, s =>
    match step p xs s with
    | .more t => observe p xs k t
    | .stop o => some o

theorem observe_sound (h : observe p xs k s = some o) : Finishes (step p xs) s o := by
  induction k generalizing s with
  | zero => contradiction
  | succ k ih =>
    rw [observe] at h
    split at h
    · exact .more ‹_› (ih h)
    · cases h; exact .stop ‹_›

end Oath.BIR.Slice
