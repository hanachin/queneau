import SiteCatalog

/-! Recognize a constant by its exact MRI instruction and pool record.
    Only supported values have a byte rendering. Neither the Cop nor
    a proposed replacement supplies the expected text. -/
namespace Site
open Flow

abbrev Bytes := List UInt8

def convert : Array Label :=
  #[plain "dup", ⟨"objtostring",0,[(send "to_s" 0 20).operands.headD (.word 0)]⟩, plain "anytostring"]

def utf8 (p : Pool) (l : Label) : Option Nat := do
  guard (["putobject","dupstring","dupchilledstring"].contains l.opcode)
  let [.word i] := l.operands | none
  let v ← p[i]?
  guard (v.tag == 69 && v.fields[0]? == some 1 && (String.fromUTF8? v.bytes).isSome)
  return i

namespace Pieces
open Flow.Machine

def bytes (text : String) : Bytes := text.toUTF8.data.toList

def frozen (p : Pool) (l : Label) : Option (Value × Bytes) := do
  let ⟨"putobject",_,[.word i]⟩ := l | none
  guard (utf8 p l == some i)
  let lit ← p[i]?
  return (← Machine.literal p i, lit.bytes.data.toList)

def value (p : Pool) : Label → Option Value
  | ⟨"putobject",_,[.word i]⟩ => Machine.literal p i
  | ⟨"putnil",_,[]⟩ => some .nil
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ => some (.integer 0)
  | ⟨"putobject_INT2FIX_1_",_,[]⟩ => some (.integer 1)
  | _ => none

def endpoint (p : Pool) (i : Nat) : Option String := do
  match ← Machine.literal p i with
  | .integer n => return toString n
  | .nil => return ""
  | _ => none

-- With neither endpoint, Range#inspect writes both nils explicitly.
-- Range#to_s still interpolates them as two empty strings.
def rangeText (p : Pool) (v : IBF.Literal) (inspect : Bool) : Option Bytes := do
  guard (v.tag == 73 && v.bytes.isEmpty)
  let [0,3,x,y,e] := v.fields.toList | none
  guard (e ≤ 1)
  let a ← endpoint p x
  let b ← endpoint p y
  let op := if e == 1 then "..." else ".."
  if inspect && a.isEmpty && b.isEmpty then return bytes ("nil" ++ op ++ "nil")
  return bytes (a ++ op ++ b)

-- Symbols are interpolated through to_s, not inspect. Do not accept
-- an unknown encoding, a float, or a range with user-defined endpoints.
def display (p : Pool) : Value → Option Bytes
  | .integer n => some (bytes (toString n))
  | .bool b => some (bytes (toString b))
  | .nil => some []
  | .ref i => do
    let v ← p[i]?
    if v.tag == 84 && v.fields == #[2,1] then
      guard (v.bytes.data.all (· < 128))
      return v.bytes.data.toList
    rangeText p v false

def rendered (p : Pool) (l : Label) : Option Bytes := value p l >>= display p

-- A literal may replace the whole expression only when it also
-- allocates a fresh mutable string. Chilled and frozen loads differ.
def copy (p : Pool) (l : Label) : Option Bytes := do
  guard (l.opcode == "dupstring")
  let i ← utf8 p l
  return (← p[i]?).bytes.data.toList

end Pieces
end Site
