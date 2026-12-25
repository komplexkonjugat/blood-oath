import Oath.BIR.Contract
import Oath.BIR.Equiv

/- Consumer inputs to the scalar bridge. None of these declarations
   supplies an instruction, control-flow edge, or execution tree. -/
namespace Checks
open Oath Oath.Term Oath.BIR

def remainingContract : Contract :=
  let sum := Expr.add (.input 0) (.input 1)
  let part := Expr.add (.input 0) (.input 1)  -- result + x under the postcondition binder
  let total := Expr.add part (.input 2)
  ⟨"oath_input:demo.remaining".toList.map Char.toNat, .u8,
   .le sum (.lit 60), some (.fits .u16 sum),
   .predicate (.both (.both (.fits .u16 part) (.fits .u16 total)) (.eq total (.lit 60))),
    (0,0),false,false⟩

def midpointContract : Contract :=
  ⟨"example:example.midpoint_u32".toList.map Char.toNat, .u32,
    .lt (.input 0) (.input 1), none, .mean, (0,1),false,false⟩

def countdownContract : Contract :=
  ⟨"oath_input:demo.countdown".toList.map Char.toNat, .u8,
    .lt (.lit 0) (.input 0), none, .predicate (.eq (.input 0) (.lit 0)), (1,0),true,true⟩

def recedeContract : Contract :=
  {countdownContract with
    name := "oath_input:demo.recede".toList.map Char.toNat
    post := .predicate (.eq (.input 0) (.lit 1))}

def million := [false,false,false,false,false,false,true,false,false,true,
                false,false,false,false,true,false,true,true,true,true]

def doubleClaim : Frozen :=
  ⟨"oath_input:demo.double".toList.map Char.toNat,
    lam N (lessEq ♯0 (digits million)), lam N (glob 127 ⋆ numeral 2 ⋆ ♯0), 5⟩

def repeatedClaim : Frozen :=
  {doubleClaim with name := "oath_input:demo.repeated".toList.map Char.toNat, witness := 3}

def bisectClaim : Frozen :=
  {doubleClaim with name := "oath_input:demo.bisect".toList.map Char.toNat}

def splitClaim : Frozen :=
  {doubleClaim with name := "oath_input:demo.split".toList.map Char.toNat}

def recursiveComparison : Oath.BIR.Equiv :=
  ⟨doubleClaim.domain,doubleClaim.function,bisectClaim.name,splitClaim.name,5,5⟩

def comparison : Oath.BIR.Equiv :=
  ⟨doubleClaim.domain,doubleClaim.function,repeatedClaim.name,doubleClaim.name,3,5⟩

theorem double_interprets :
    doubleClaim.Interprets (fun n => decide (n ≤ 1000000)) (fun n => 2*n) := by
  intro D l n
  have limit := l.digit_denotes million
  rw [show magnitude million = 1000000 by decide +kernel] at limit
  constructor
  · exact (Conv.root .beta).trans (l.base.le (.refl _) limit)
  · exact (Conv.root .beta).trans (l.product (.refl _) (.refl _))

theorem remaining_value (h : remainingContract.Adequate p) (a b : Nat)
    (ha : a < 256) (hb : b < 256) :
    (a+b ≤ 60 → Completes p .contract (inputs a b) (.normal (60-a-b))) ∧
      (60 < a+b ↔ Completes p .contract (inputs a b) .denied) := by
  obtain ⟨ret,exc⟩ := h.point a b ⟨ha,hb⟩
  change (decide (a+b ≤ 60) = false ↔ _) at exc
  refine ⟨fun d => ?_,by simpa only [decide_eq_false_iff_not,Nat.not_le] using exc⟩
  obtain ⟨n,fin,post⟩ := ret (decide_eq_true d)
  change (_ && decide (n+a+b = 60)) = true at post
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp post).2
  rw [show 60-a-b = n by omega]
  exact fin

theorem midpoint_value (h : midpointContract.Adequate p) (lo hi : Nat)
    (a : lo < 2^32) (b : hi < 2^32) :
    (lo < hi → Completes p .contract (inputs lo hi) (.normal ((lo+hi)/2)) ∧
      Mean lo hi ((lo+hi)/2)) ∧
      (hi ≤ lo ↔ Completes p .contract (inputs lo hi) .denied) := by
  obtain ⟨ret,exc⟩ := h.point lo hi ⟨a,b⟩
  change (decide (lo < hi) = false ↔ _) at exc
  refine ⟨fun d => ?_,by simpa only [decide_eq_false_iff_not,Nat.not_lt] using exc⟩
  obtain ⟨n,fin,post⟩ := ret (decide_eq_true d)
  change Mean lo hi n at post
  rw [← post.2.2.1]
  exact ⟨fin,post⟩

end Checks
