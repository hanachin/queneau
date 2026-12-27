import IBFReader

/-! ibf_dump_object_* payloads. Keep the entire type byte (including frozen
    and internal bits), the exact bit pattern of floats and large integers,
    encoding, coderange, order of hash entries and all object references. -/
namespace IBF

structure Literal where
  tag : Nat
  fields : Array Nat
  bytes : ByteArray
  deriving DecidableEq

private def literal (tag : Nat) : Read Literal := do
  let kind := tag % 32
  let empty := ByteArray.empty
  if tag &&& 32 != 0 then
    require ([17, 18, 19, 21, 22].contains kind) "special"
    return ⟨tag, #[← small], empty⟩
  if [4, 9, 10, 12, 14, 15].contains kind then align 8
  match kind with
  | 2 => return ⟨tag, #[← small], empty⟩
  | 4 => return ⟨tag, #[], ← takeBytes 8⟩
  | 5 | 20 =>
    let info ← small
    let idx := info / 4
    let enc ← if idx > 12 then do pure (12 + (← reference (idx - 12))) else pure idx
    return ⟨tag, #[enc, info % 4], ← takeBytes (← small)⟩
  | 6 => return ⟨tag, #[← byte, ← reference (← small)], empty⟩
  | 7 | 8 =>
    let n ← small
    return ⟨tag, ← refs (if kind == 8 then 2*n else n), empty⟩
  | 9 =>
    let cls ← native 8
    let len ← native 8
    require (cls == 0 && len == 3) "range_header"
    let a ← reference (← native 8)
    let b ← reference (← native 8)
    return ⟨tag, #[cls, len, a, b, ← native 8], empty⟩
  | 10 =>
    let signed ← native 8
    let digits := if signed < 2^63 then signed else 2^64 - signed
    return ⟨tag, #[signed], ← takeBytes (digits * 4)⟩
  | 12 =>
    let id ← native 8
    return ⟨tag, #[id], ← takeBytes (← native 8)⟩
  | 14 | 15 => return ⟨tag, #[← reference (← native 8), ← reference (← native 8)], empty⟩
  | 26 =>
    let subtype ← small
    if subtype == 16 then return ⟨tag, #[subtype], empty⟩
    require (subtype == 15) "imemo"
    let n ← small
    let mut entries := #[subtype]
    for _ in [:n] do
      entries := (entries.push (← reference (← small))).push (← small)
    return ⟨tag, entries, empty⟩
  | _ => throw "literal"

private def offsets (h : Header) : Read (Array Nat) := do
  let size := (← get).bytes.size
  seek h.pool size
  let mut pos := 0
  let mut starts := #[]
  for _ in [:h.objects] do
    let delta ← small
    pos := pos + delta
    require (delta > 0 && pos < h.pool && pos % 4 == 0) "object_offset"
    starts := starts.push pos
  atPos size
  require (starts[0]? == some (h.index + 4*h.count)) "object_start"
  return starts.push h.pool

def literals (h : Header) : Read (Array Literal) := do
  let starts ← offsets h
  let mut pool := #[]
  -- Reading a container may append its children to the order array.
  for i in [:h.objects] do
    let some id := (← get).order[i]? | throw "unreferenced"
    let some start := starts[id]? | throw "object"
    let some stop := starts[id+1]? | throw "object"
    seek start stop
    let obj ← literal (← byte)
    if id + 1 < h.objects then align 4
    atPos stop
    pool := pool.push obj
  return pool

end IBF
