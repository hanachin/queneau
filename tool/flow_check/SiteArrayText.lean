import SiteLiteral

/-! Array interpolation uses inspect on each element. Quoting is part
    of the result. Keep the admitted alphabet small and distinct from
    the unquoted conversion of a bare Symbol or nil. -/
namespace Site.Pieces.Elements
open Flow Flow.Machine

def special (b : UInt8) : Bool := b == 36 || b == 64 || b == 123

def escape : Bytes → Bytes
  | [] => []
  | b :: more =>
    let slash := b == 34 || b == 92 || (b == 35 && more.head?.any special)
    (if slash then [92] else []) ++ b :: escape more

def quoted (bs : Bytes) : Option Bytes := do
  guard (bs.all fun b => 32 ≤ b && b ≤ 126)
  return 34 :: escape bs ++ [34]

def alpha (b : UInt8) := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

def identifier (bs : Bytes) :=
  bs.head?.any alpha && bs.all fun b => alpha b || (48 ≤ b && b ≤ 57)

-- A known operand keeps its exact word or pool reference. A duplicated
-- string must be private and have the specified bytes at inspection.
inductive Item where
  | known (v : Value)
  | privateText (bs : Bytes)
  deriving DecidableEq

def template (p : Pool) (l : Label) : Option Bytes := do
  guard (l.opcode == "dupstring" || l.opcode == "dupchilledstring")
  let i ← utf8 p l
  return (← p[i]?).bytes.data.toList

def load (p : Pool) (l : Label) : Option Item :=
  ((value p l).map Item.known).orElse fun _ => (template p l).map Item.privateText

def inspect (p : Pool) : Item → Option Bytes
  | .privateText bs => quoted bs
  | .known .nil => some (bytes "nil")
  | .known (.ref i) => do
    let v ← p[i]?
    if v.tag == 73 then return ← rangeText p v true
    if v.tag == 69 then
      let (_,bs) ← frozen p (word "putobject" i)
      quoted bs
    else
      let bs ← display p (.ref i)
      if v.tag != 84 then return bs
      guard (identifier bs)
      return 58 :: bs
  | .known v => display p v

def members (p : Pool) (i : Nat) : Option (List Value) := do
  let arr ← p[i]?
  guard (arr.tag == 199 && arr.bytes.isEmpty)
  arr.fields.toList.mapM (Machine.literal p)

def unpack (p : Pool) (xs : List Label) : Label → Option (List Item)
  | ⟨"newarray",_,[.word n]⟩ => do
    guard (n == xs.length)
    xs.mapM (load p)
  | ⟨"duparray",_,[.word i]⟩ => do
    guard xs.isEmpty
    return (← members p i).map Item.known
  | _ => none

def brackets (parts : List Bytes) : Bytes :=
  91 :: List.intercalate [44,32] parts ++ [93]

def render (p : Pool) (xs : List Label) (l : Label) : Option Bytes := do
  let items ← unpack p xs l
  return brackets (← items.mapM (inspect p))

end Site.Pieces.Elements
