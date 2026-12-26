import Oath.BIR.Slice
import Oath.BIR.Decode

/- Library is a distinct wire profile. fn_defs gives the id of each
   physical frame. The reference table, call targets and names all use
   definition ids. The decoder only accepts a reachable entry and direct
   scalar leaves; no extra definitions, stubs or external bindings. -/
namespace Oath.BIR.Slice
open Wire

def viewType (prior : List Ty) : Read Ty := do
  match ← byte with
  | 0 => return .unit
  | 1 => return .bool
  | 2 =>
    let t ← scalar
    guard (t = .u32 ∨ t = .u64)
    return t
  | 6 =>
    guard ((← index prior) = .u32)
    return .view (some (← uint))
  | 7 =>
    guard ((← index prior) = .u32)
    return .view none
  | _ => failure

def program (name : List Nat) (b : Body) : Program :=
  ⟨name,b.fn.params,b.fn.result,b.fn.blocks,b.plans,[],none⟩

def envelope : Read Image := do
  [66,73,82,1,31].forM expect
  let target ← text
  expect 2 -- Library
  zeros 5 -- capacity, unchecked_bounds, selected entry 0, arena, process
  guard ((← vec 1 text) = [target])
  let count ← uint 32
  guard (count > 0)
  let symbols ← many count do
    expect 0
    many 4 (uint 0xffffffffffffffff)
  guard symbols.Nodup
  let nt ← uint 8
  let mut types := []
  for _ in [:nt] do types := types ++ [← viewType types]
  guard types.Nodup
  zeros 7
  let ids ← vec count (idBelow count)
  guard (ids.length = count ∧ ids.Nodup ∧ ids.head? = some 0)
  guard ((← uint) = count)
  let bodies ← ids.mapM fun i => do
    let len ← uint 65536
    let bytes ← get
    let some (f,[]) := (functionBody types i (i == 0)).run (bytes.take len) | failure
    guard f.exported.isNone
    set (bytes.drop len)
    return f
  expect 0 -- services
  guard ((← uint) = count)
  let names ← ids.mapM fun i => do
    guard ((← uint) = i)
    text
  guard names.Nodup
  expect 0 -- runtime
  expect 1 -- Some (empty ABI plan)
  zeros 4
  let head :: rest := bodies.zip names | failure
  let main := program head.2 head.1
  guard (main.params.any Ty.isView)
  let calls := targets main.blocks
  guard (calls.length = ids.tail.length ∧ ids.tail.all calls.contains)
  let leaves ← (ids.tail.zip rest).mapM fun (id,b,name) => do
    guard (b.fn.params = [.u32,.u32] ∧ b.fn.result = .u32 ∧ b.plans.isEmpty ∧
      (targets b.fn.blocks).isEmpty)
    let leaf := program name b
    guard (!leaf.wide && !leaf.wordOps)
    return (id,leaf)
  return ⟨main,leaves⟩

def decode (bytes : List Nat) : Option Image := do
  guard (bytes.length ≤ 65536)
  let (p,[]) ← envelope.run bytes | none
  return p

end Oath.BIR.Slice
