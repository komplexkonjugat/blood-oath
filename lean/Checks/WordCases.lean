import Checks.Translator

/- A refusal applies to every envelope decoding to the indicated program,
   including the independently compiled v31 fixtures. Share the typed
   blocks and the exact edit between kernel observations and CLI tests. -/
namespace Checks.WordCases
open Oath.BIR

structure Case where
  label : String
  wire : String
  name : String
  blocks : List (List Instr)
  real : Computation
  bad : Computation
  x : Nat
  wrong : Nat
  actual : Outcome
  steps : Nat

def Case.claim (c : Case) := pointClaim c.name c.x c.wrong
def Case.program (c : Case) : Program := ⟨c.claim.name,[.i64],.i64,c.blocks,[],[],none⟩

private def input : Instr := .copy (.reg 0) (.slot 0) false
private def byte := Expr.narrow 8 (.input 0)

def width : Case :=
  let block := [input,.extend 1 0 .i64 .u64,.const 2 .u64 8,
    .binary 3 .u64 .shl true 1 2 (some 2),.trunc 4 3 .u64 .u16,.extend 5 4 .u16 .i64,.ret 5]
  let result := fun w => Computation.scalar (.guard (.lt (.lit 8) (.lit 64))
    (.returned (.narrow w (.shl 64 (.input 0) (.lit 8)))))
  ⟨"width","clip","clip",[block],result 16,result 8,1,0,.normal 256,7⟩

private def test (ops : List Instr) (n : Nat) :=
  [ops ++ [.const 4 .u8 n,.binary 5 .u8 .eq false 3 4 (some 1),.branch 5 2 3],
   [.const 7 .i64 0,.copy (.slot 1) (.reg 7) false,.jump 4],
   [.const 6 .i64 1,.copy (.slot 1) (.reg 6) false,.jump 4],
   [.jump 1],[.copy (.reg 8) (.slot 1) true,.ret 8]]

private def equal (e : Expr) (n : Nat) : Tree :=
  .branch (.eq e (.lit n)) (.returned (.lit 1)) (.returned (.lit 0))

def mask : Case :=
  let blocks := test [input,.trunc 1 0 .i64 .u8,.const 2 .u8 4,
    .binary 3 .u8 .shl true 1 2 (some 2)] 0
  let result := fun a => Computation.scalar (.guard (.lt (.lit 4) (.lit 8)) (equal a 0))
  ⟨"mask","left","left",blocks,result (.shl 8 byte (.lit 4)),result (.mul byte (.lit 16)),
    16,0,.normal 1,12⟩

private def shift (n : Nat) (inferred : Bool) (site : Nat) : List Instr :=
  [.const 0 .u8 n,.copy (.reg 1) (.slot 0) false,.trunc 2 1 .i64 .u8,
   .binary 3 .u8 .shr inferred 0 2 (some site)]

def arithmetic : Case :=
  -- The sign-extended all-ones byte stays 255 at every legal count.
  let result := fun a => Computation.scalar (.guard (.lt byte (.lit 8)) (equal a 255))
  ⟨"arithmetic","right","right",test (shift 255 false 2) 255,
    result (.shr (.lit 255) byte),result (.lit 255),1,1,.normal 0,13⟩

private def count (inferred : Bool) : Case :=
  let block := shift 1 inferred 1 ++ [.extend 4 3 .u8 .i64,.ret 4]
  let ret := Tree.returned (.shr (.lit 1) byte)
  ⟨if inferred then "inferred" else "checked",if inferred then "inferred" else "count","count",
    [block],.scalar (.guard (.lt byte (.lit 8)) ret),.scalar ret,if inferred then 9 else 8,0,
    if inferred then .proofGap (some 1) else .trap .shiftOutOfBounds (some 1),4⟩

def checked := count false
def inferred := count true

def andOr : Case :=
  let blocks := test [input,.trunc 1 0 .i64 .u8,.const 2 .u8 1,
    .binary 3 .u8 .bitAnd false 1 2 (some 2)] 0
  let result := fun op => Computation.scalar (equal (.zip op 8 byte (.lit 1)) 0)
  ⟨"and","parity","parity",blocks,result false,result true,0,0,.normal 1,12⟩

private def paint (bound : Bounds) : List (List Instr) :=
  [[.const 0 .u8 2,.const 1 .u64 2,.const 16 .u64 2,
    .binary 17 .u64 .eq false 1 16 (some 1),.branch 17 1 2],
   [.memory (.fill 2 2 0),.copy (.slot 1) (.reg 2) false,.copy (.reg 3) (.slot 0) false,
    .extend 4 3 .i64 .u64,.const 5 .i64 2,.copy (.reg 6) (.slot 0) false,
    .binary 7 .i64 .rem true 6 5 (some 13),.extend 8 7 .i64 .u64,.const 9 .u8 1,
    .memory (.load 10 1 8 .checked (some 10)),.binary 11 .u8 .bitOr false 10 9 (some 9),
    .memory (.store 1 4 11 bound (some 4)),.const 12 .unit 0,.const 13 .u64 0,
    .memory (.load 14 1 13 .proved (some 18)),.extend 15 14 .u8 .i64,.ret 15],
   [.trap .bounds (some 1)]]

private def update (erase skipBound : Bool) : Computation :=
  let x := Expr.input 0
  let i := Expr.rem x (.lit 2)
  let a := ByteExpr.fill (.lit 2)
  let v := if erase then Expr.lit 1 else .zip true 8 (.get a i) (.lit 1)
  let ret := Structured.Path.guard (.lt (.lit 0) (.lit 2)) (.returned (.get (a.put x v) (.lit 0)))
  let write := if skipBound then ret else .guard (.lt x (.lit 2)) ret
  .structured (.branch (.eq (.lit 2) (.lit 2))
    (.guard (.lt (.lit 0) (.lit 2)) (.guard (.lt i (.lit 2)) write)) .fault)

def neighbor : Case :=
  ⟨"neighbor","paint","paint",paint .checked,update false false,update true false,0,1,.normal 3,22⟩

def proved : Case :=
  ⟨"proved","proved","paint",paint .proved,update false false,update false true,2,2,.proofGap (some 4),17⟩

def all := [width,mask,arithmetic,checked,inferred,andOr,neighbor,proved]

end Checks.WordCases
