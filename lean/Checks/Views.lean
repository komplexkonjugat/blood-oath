import Checks.Translator
import Oath.BIR.SliceEquiv

/- Reproduce the three imports from the distributed mathematical DAG.
   The checker sees every declaration and proof after relocation. The
   native tests reproduce the remaining segments from actual sources. -/
namespace Checks
open Oath Oath.Term Oath.BIR

def viewLibrary (g : Graph) : Graph := Id.run do
  let mut m := Graph.statements g
  let mut ps := Graph.proofs g
  let mut out := []
  for (deps,count) in [([],202),([0],17),([1],175)] do
    let ds := m.take count
    let n := (ds.filter (·.definition.isNone)).length
    out := out ++ [Segment.mk deps ds (ps.take n)]
    m := m.drop count
    ps := ps.drop n
  return if m.isEmpty && ps.isEmpty then out else []

def viewFixture (lib : Graph) (name : String) : IO Graph := do
  let mut g := lib
  let suffix := if name == "mixed" then "graph" else "fault"
  let mut lines := (← IO.FS.readFile s!"Checks/views/{name}-{suffix}.hex").splitOn "\n"
  for deps in (if name == "call" then [[2],[3],[0],[3,4,5]] else [[2],[3]]) do
    let s :: p :: rest := lines | throw (IO.userError s!"missing {name} frames")
    let .ok (m,ps) := Frame.decode (← unhex s) (← unhex p)
      | throw (IO.userError s!"invalid {name} frames")
    lines := rest
    g := g ++ [⟨deps,m,ps⟩]
  unless lines == [""] do throw (IO.userError s!"unexpected {name} frames")
  return g

namespace Views
open Oath.BIR.Slice

def claim : Spec := ⟨[.view none],.u32,394,395,396,397,
  [(394,lam lists Y),(395,lam lists (numeral 1)),(396,lam lists Y),(397,lam lists (numeral 1))]⟩

def meaning : Meaning := ⟨fun _ => true,fun _ => 1,fun _ => true,fun _ => 1⟩

def marked (xs : List Nat) : Inputs := [.view none xs]
def readRequest : Request :=
  ⟨"oath_input:probe.read".toList.map Char.toNat,none,marked [0]⟩
def callRequest : Request :=
  ⟨"oath_input:probe.call".toList.map Char.toNat,
    some ("oath_input:probe.mid".toList.map Char.toNat),marked []⟩

theorem interprets : claim.Interprets meaning := by
  constructor
  intro D _ eq xs ts
  match xs, ts with
  | [_], _ =>
    exact ⟨(one (eq (394,lam lists Y) (by decide)) _).conv,
      (one (eq (395,lam lists (numeral 1)) (by decide)) _).conv,
      (one (eq (396,lam lists Y) (by decide)) _).conv,
      (one (eq (397,lam lists (numeral 1)) (by decide)) _).conv⟩
  | _::_::_, h => simp [claim] at h

end Views
end Checks
