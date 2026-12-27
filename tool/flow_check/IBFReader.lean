import Std
import Opcodes
import Compact

/-! Cursor for MRI 4.1 IBF. Every read is bounded by the enclosing section
    and the actual input. Compact integers are big endian, even on x86. -/
namespace IBF

structure Options where
  nodeIds : Bool := false
  traceEvents : Bool := false
  deriving Inhabited

structure Cursor where
  bytes : ByteArray
  pos : Nat
  stop : Nat
  bodies : Nat
  objects : Nat
  order : Array Nat := #[0]
  ids : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert 0 0

abbrev Read := StateT Cursor (Except String)

def require (ok : Bool) (error : String) : Read Unit := do
  unless ok do throw error

@[inline] def position : Read Nat := return (← get).pos

def seek (start stop : Nat) : Read Unit := do
  require (start ≤ stop && stop ≤ (← get).bytes.size) "section"
  modify fun s => {s with pos := start, stop}

def atPos (n : Nat) : Read Unit := do
  require ((← position) == n) "offset"

def takeBytes (n : Nat) : Read ByteArray := do
  let s ← get
  let endPos := s.pos + n
  require (endPos ≤ s.stop) "truncated"
  set {s with pos := endPos}
  return s.bytes.extract s.pos endPos

@[inline] def byte : Read Nat := do
  let s ← get
  if s.pos ≥ s.stop then throw "truncated"
  let some v := s.bytes[s.pos]? | throw "truncated"
  set {s with pos := s.pos + 1}
  return v.toNat

def align (n : Nat) : Read Unit := do
  let size := (n - (← position) % n) % n
  for _ in [:size] do require ((← byte) == 0) "padding"

def nativeAt (p width : Nat) : Read Nat := do
  let s ← get
  require (p + width ≤ s.stop) "native"
  let data := s.bytes.extract p (p + width)
  let some (v, []) := Native.unpack width data.data.toList | throw "native"
  return v

def native (width : Nat) : Read Nat := do
  let v ← nativeAt (← position) width
  modify fun s => {s with pos := s.pos + width}
  return v

def small : Read Nat := do
  let first ← byte
  let (n, high) := Compact.header 8 first
  if n == 0 then return high
  let tail ← takeBytes n
  let some (v, []) := Compact.collect n high tail.data.toList | throw "compact"
  require (Compact.width v == n) "noncanonical"
  return v

def values (n : Nat) : Read (Array Nat) := do
  require ((← position) + n ≤ (← get).stop) "count"
  let mut out := #[]
  for _ in [:n] do out := out.push (← small)
  return out

-- First-use numbering preserves sharing. Strict mode keeps all local names.
def reference (raw : Nat) : Read Nat := do
  let s ← get
  require (raw < s.objects) "reference"
  if let some id := s.ids[raw]? then return id
  let id := s.order.size
  set {s with order := s.order.push raw, ids := s.ids.insert raw id}
  return id

def refs (n : Nat) : Read (Array Nat) := do
  let xs ← values n
  xs.mapM reference

structure Header where
  count : Nat
  objects : Nat
  index : Nat
  pool : Nat

def header (stamp : Nat) : Read Header := do
  require ((← takeBytes 4) == "YARB".toUTF8) "magic"
  require ((← native 4) == 4 && (← native 4) == 1) "version"
  require ((← native 4) == (← get).bytes.size && (← native 4) == 0) "size"
  let count ← native 4
  let objects ← native 4
  let index ← native 4
  let pool ← native 4
  let hi ← native 4
  let lo ← native 4
  require (stamp > 0 && stamp == hi * 2^32 + lo) "source_hash"
  require ((← native 4) == 0x086c) "abi"
  require (count > 0 && index ≥ 48 && index % 4 == 0 && index + 4 * count ≤ pool) "iseq_index"
  require (objects > 0 && pool + objects ≤ (← get).bytes.size) "object_index"
  modify fun s => {s with bodies := count, objects}
  return ⟨count, objects, index, pool⟩

end IBF
