import Oath.Module
import Oath.SHA256

/- Independent OCS1/OCP1 reader. It returns untrusted tables, never an
   environment. All names, lengths and tags use the canonical wire order.
   The proof budget is what remains after statements and definitions. -/
namespace Oath.Frame

def maxBytes := 524288

private structure Cursor where
  data : ByteArray
  pos : Nat
  remaining : Nat

private abbrev Read := StateT Cursor Option

private def byte : Read Nat := do
  let c ← get
  let some b := c.data[c.pos]? | failure
  set {c with pos := c.pos+1}
  return b.toNat

private def uint (limit : Nat := 0xffffffff) : Read Nat := do
  let mut n := 0
  for i in [:5] do
    let b ← byte
    guard (i == 0 || b != 0)
    n := n + ((b % 128) <<< (7*i))
    guard (n ≤ limit)
    if b < 128 then return n
  failure

def uintAt (bytes : ByteArray) (pos limit : Nat) : Option (Nat × Nat) := do
  let (value,c) ← (uint limit).run ⟨bytes,pos,0⟩
  return (value,c.pos)

private def prims : Array Prim := #[
  .nat,.zero,.succ,.natElim, .vector,.nil,.cons,.vecElim,
  .id,.refl,.idElim, .sigma,.pair,.first,.second,
  .bool,.yes,.no,.boolElim,.boolElim1, .list,.empty,.link,.listElim,.listElim1]

private def node : Read Node := do
  match ← byte with
  | 0 => return .var (← uint)
  | 1 => return .univ (← uint)
  | 2 => return .pi (← uint) (← uint)
  | 3 => return .lam (← uint) (← uint)
  | 4 => return .app (← uint) (← uint)
  | 5 =>
    let some c := prims[← byte]? | failure
    return .con c
  | 6 => return .glob (← uint)
  | _ => failure

private def many (n : Nat) (read : Read α) : Read (List α) := do
  let mut xs := []
  for _ in [:n] do xs := (← read) :: xs
  return xs.reverse

private def terms : Read Terms := do
  let n ← uint 8192
  let c ← get
  guard (0 < n && n ≤ c.remaining)
  set {c with remaining := c.remaining - n}
  many n node

private def declaration : Read Declaration := do
  let n ← uint 64
  let c ← get
  guard (0 < n && c.pos + n ≤ c.data.size)
  let some name := String.fromUTF8? (c.data.extract c.pos (c.pos+n)) | failure
  guard (validLabel name)
  set {c with pos := c.pos+n}
  let statement ← terms
  match ← byte with
  | 0 => return ⟨name,statement,none⟩
  | 1 => return ⟨name,statement,some (← terms)⟩
  | _ => failure

private def tables (data : ByteArray) (start budget count : Nat) (read : Read α) :
    Option (List α × Nat) := do
  let list : Read (List α) := do many (← uint (min 512 count)) read
  let (xs,c) ← list.run ⟨data,start,budget⟩
  guard (c.pos == data.size)
  return (xs,c.remaining)

/-- A containing graph can lower these limits before the local table
    counts are read. It cannot raise either standalone bound. -/
def decode (ocs ocp : ByteArray) (decls := 512) (nodes := 32768) :
    Except String (Module × List Terms) := do
  if ocs.size > maxBytes || ocp.size > maxBytes || ocp.size < 69 then throw "invalid file size"
  unless ocs.extract 0 4 == ByteArray.mk #[79,67,83,1] do throw "expected OCS1"
  unless ocp.extract 0 4 == ByteArray.mk #[79,67,80,1] do throw "expected OCP1"
  let stop := ocp.size - 32
  let payload := ocp.extract 0 stop
  unless ocp.extract stop ocp.size == sha256 payload do throw "proof checksum mismatch"
  unless ocp.extract 4 36 == sha256 ocs do throw "statement digest mismatch"
  let some (m,remaining) := tables ocs 4 (min 32768 nodes) decls declaration | throw "malformed statements"
  unless bounded m [] do throw "invalid module bounds or labels"
  let some (ps,_) := tables payload 36 remaining 512 terms | throw "malformed proofs"
  -- The reader charges the aggregate budget. The judgment checks the
  -- exact number and order of theorem bodies, including surplus tables.
  return (m,ps)

def readFile (path : System.FilePath) (limit := maxBytes) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut bytes := ByteArray.empty
    for _ in [:limit+1] do
      let chunk ← h.read (min 65536 (limit+1-bytes.size)).toUSize
      if chunk.isEmpty then break
      bytes := bytes ++ chunk
      if bytes.size > limit then throw (IO.userError s!"{path}: file exceeds {limit} bytes")
    return bytes

end Oath.Frame
