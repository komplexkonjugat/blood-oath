import Checks.Runner

/- Reproduce kernel/core/conversion_tests.blood at the same seed. The tape
   check detects accidental changes to the draw order. Only the test
   generator uses a pseudo-random stream. -/
namespace Checks
open Oath Oath.Term

private abbrev Gen := StateT (UInt64 × ByteArray) Option

-- SplitMix64 and std.Tape.pick in Blood 0.0.22. This fixed tape never
-- needs a second draw; fail if a word would have to be discarded.
private def pick (n : Nat) : Gen Nat := do
  let (s,tape) ← get
  let z := s + 11400714819323198485
  let a := (z ^^^ (z >>> 30)) * 13787848793156543929
  let b := (a ^^^ (a >>> 27)) * 10723151780598845931
  let x := (b ^^^ (b >>> 31)).toNat
  guard (x ≥ (2^64) % n)
  let v := x % n
  set (z,tape.push v.toUInt8)
  return v

private def genNat : Nat → Nat → Gen Term
  | 0, scope => do
    if scope == 0 then return con .zero
    if (← pick 2) != 0 then return con .zero
    return var (← pick scope)
  | d+1, scope => do
    let n := con .nat
    let a ← genNat d scope
    match ← pick 6 with
    | 0 => return con .succ ⋆ a
    | 1 => return lam n ♯0 ⋆ a
    | 2 => return lam n (← genNat d (scope+1)) ⋆ a
    | 3 =>
      let flag := if (← pick 2) != 0 then con .yes else con .no
      return con .boolElim ⋆ lam (con .bool) n ⋆ a ⋆ (← genNat d scope) ⋆ flag
    | 4 =>
      let arg := if (← pick 2) != 0 then ♯0 else con .succ ⋆ con .zero
      return con .natElim ⋆ lam n n ⋆ a ⋆ lam n (lam n (con .succ ⋆ ♯0)) ⋆ arg
    | _ => return lam n (lam n ♯1) ⋆ a ⋆ (← genNat d scope)

private def pair (i : Nat) : Gen (Term × Term) := do
  let scope := 1 + (← pick 3)
  let n := con .nat
  let a ← genNat 3 scope
  let b ← match i % 4 with
    | 0 => pure a
    | 1 => pure (lam n ♯0 ⋆ a)
    | 2 => pure (con .succ ⋆ a)
    | _ => genNat 3 scope
  let close := fun t => (List.range scope).foldl (fun x _ => lam n x) t
  return (close a,close b)

-- No identity or common-callee shortcuts. As in Blood, reduction is
-- shared with the optimized algorithm. Exhaustion aborts the comparison.
private def reference : Nat → Term → Term → Run Bool
  | 0, _, _ => failure
  | d+1, a, b => do
    tick
    let x ← weak [] .start maxDepth a
    let y ← weak [] .start maxDepth b
    match x.val, y.val with
    | .app f p, .app g q | .lam f p, .lam g q | .pi f p, .pi g q =>
      if !(← reference d f g) then return false
      reference d p q
    | .con c, .con e => return c == e
    | .var i, .var j | .glob i, .glob j | .univ i, .univ j => return i == j
    | _, _ => return false

private def comparePair (a b : Term) : Run (Term × Bool × Bool) := do
  let x ← infer [] .start maxDepth [] a
  let y ← infer [] .start maxDepth [] b
  guard (← reference maxDepth x.val y.val)
  let fast := match ← equal [] .start maxDepth a b with
    | .yes _ => true
    | .miss => false
  return (x.val,fast,← reference maxDepth a b)

def conversion (r : Runner) : IO Unit := do
  let mut tape := (27483,ByteArray.empty)
  let mut hits := 0
  for i in [:128] do
    let some ((a,b),next) := (pair i).run tape | throw (IO.userError s!"tape at {i}")
    tape := next
    let some ((ty,fast,slow),_) := (comparePair a b).run 250000
      | throw (IO.userError s!"conversion refused at {i}")
    require s!"conversion at {i}" (fast == slow)
    if i % 4 < 2 then require "equal" fast
    if i % 4 == 2 then require "unequal" (!fast)
    if fast then hits := hits + 1
    -- Check convertibility as a closed equality proof against separate
    -- statement and proof tables in both executables.
    r.computes s!"conversion {i}" ty a b slow
  let digest := ByteArray.mk #[0x77,0x64,0x7e,0xcc,0x43,0x53,0xf9,0x5f,0x68,0xd2,0xd4,0x1b,0xc9,0x1a,0x71,0x1d,
    0xf1,0x20,0x4e,0x5d,0xa4,0x2f,0x35,0xf3,0x02,0x1f,0x86,0xf7,0xb9,0xa2,0x26,0x3a]
  require "Blood 0.0.22 tape" (tape.2.size == 1833 && sha256 tape.2 == digest && hits == 65)
  IO.println "Checked 128 generated conversions (65 equal, 63 unequal; seed 27483)"

end Checks
