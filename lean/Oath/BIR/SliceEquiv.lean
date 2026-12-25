import Oath.BIR.SliceAdequacy

/- A swap compares two complete, independently decoded closures. The
   only erased instruction operand is the definition id of the replaced
   leaf. The ordered equality consumes both checked implementation roots
   and is quantified over the safety domain, including unordered inputs. -/
namespace Oath.BIR.Slice
open Term Model

def contextInstr : Instr → Instr
  | .access (.call d _ i j site) => .access (.call d 0 i j site)
  | op => op

def context (p : Program) := (p.params,p.result,p.blocks.map (List.map contextInstr),p.loop)

def sides (g : Graph) : Option (Nat × Nat) := do
  let r ← g.getLast?
  guard (r.spec.length = 1)
  let [_,i,j] := r.deps | none
  guard (i ≠ j)
  return (i,j)

namespace Spec
variable (c : Spec)

def validateSwap (a b : Request) (left right : List Nat) (g : Graph) :=
  let m := Graph.statements g
  (sides g).any fun (i,j) =>
    (linkRun left g i).any fun p =>
      (linkRun right g j).any fun q =>
        Slice.pinned m && c.pinned m && c.roots a g m i p && c.roots b g m j q &&
          decide (p.callee.id.isSome ∧ q.callee.id.isSome ∧
            context p.image.main = context q.image.main ∧
            theoremAt m (m.length-1) = some (c.equality p.body q.body p.callee.code q.callee.code))

def Substitutes (s : Meaning) (p q : Image) :=
  ∀ xs : Inputs, xs.map Arg.ty = c.params → s.safe xs = true →
    ∃ n, returns p xs n ∧ returns q xs n ∧ s.post xs n

structure Swap (c : Spec) (a b : Request) (s : Meaning) (p q : Image) : Prop where
  sameCaller : context p.main = context q.main
  left : c.Adequate a s p
  right : c.Adequate b s q
  substitute : c.Substitutes s p q

theorem swap_sound {u v : Callee} (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (first : c.Adequate a s p)
    (r : recover p.main u.id = some b) (den : Computes D u.code u.run) (calls : Implements p u.id u.run)
    (r' : recover q.main v.id = some b') (den' : Computes D v.code v.run) (calls' : Implements q v.id v.run)
    (h : Has D t (c.equality b b' u.code v.code)) : c.Substitutes s p q := by
  intro xs ty inside
  obtain ⟨_,proof⟩ := c.specialize (body := c.comparison b b' u.code v.code) l h
    (fun σ zs => by rw [sub_comparison,u.closed σ,v.closed σ]) ty
  have dom := c.safe_denotes l eq spec ty
  rw [inside] at dom
  have pair := proof.applyPi (l.words.base.holds_intro dom)
  change Has D _ (inst (shift 1 (glob 216 ⋆ family b u.code (actual xs) ⋆
    family b' v.code (actual xs))) _) at pair
  rw [inst_shift] at pair
  obtain ⟨_,_,left,right,e⟩ := l.loop.equalRuns l.words.base pair
    (family_denotes l den b (uniform_of_recover r) xs)
    (family_denotes l den' b' (uniform_of_recover r') xs)
  have done := normal r calls left
  have done' := normal r' calls' right
  rw [← e] at done'
  obtain ⟨n,ex,hp⟩ := first.point xs ty inside
  have agree := Outcome.normal.inj (done.2.2 _ ex.1)
  exact ⟨_,done,done',agree ▸ hp⟩

theorem checkGraph_substitution (spec : c.Interprets s) (ok : checkGraph fuel g = true)
    (accept : c.validateSwap a b left right g = true) :
    ∃ p q, decode left = some p ∧ decode right = some q ∧ c.Swap a b s p q := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨⟨i,j⟩,_,accept⟩ := any_ok accept
  obtain ⟨p,u,t,da,r,accept⟩ := linked accept
  obtain ⟨q,v,t',db,r',good⟩ := linked accept
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨lib,defs⟩,leftRoots⟩,rightRoots⟩,_,_,ctx,root⟩ := good
  have l := pins_of_checked h lib
  have eq := c.equations h defs
  obtain ⟨first,den,calls⟩ := c.roots_sound h l eq spec r leftRoots
  obtain ⟨second,den',calls'⟩ := c.roots_sound h l eq spec r' rightRoots
  exact ⟨p,q,da,db,ctx,first,second,c.swap_sound l eq spec first r den calls r' den' calls'
    (checked_root h root)⟩

end Spec
end Oath.BIR.Slice
