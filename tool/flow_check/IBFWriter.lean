import IBF

/-! An encoder for MRI 4.1's 64-bit, little-endian YARB format.
    Rebuild compact integers, alignment, headers and every section offset
    from the structured representation. Never copy from the input buffer. -/
namespace IBF.Writer

abbrev Write := StateT ByteArray (Except String)

@[inline] def check (ok : Bool) : Write Unit := do
  unless ok do throw "invalid_fields"

@[inline] def pos : Write Nat := return (← get).size

@[inline] def octet (v : Nat) : Write Unit :=
  modify fun buf => buf.push v.toUInt8

def native (n v : Nat) : Write Unit := do
  check (v < 256^n)
  for b in Native.pack n v [] do modify fun buf => buf.push b

def small (v : Nat) : Write Unit := do
  check (v < 2^64)
  for b in Compact.pack v [] do modify fun buf => buf.push b

def many (vs : Array Nat) : Write Unit := do
  for v in vs do small v

def bytes (bs : ByteArray) : Write Unit :=
  modify fun buf => buf ++ bs

def align (n : Nat) : Write Unit := do
  for _ in [:((n - (← pos) % n) % n)] do octet 0

def item {α : Type} (xs : Array α) (i : Nat) : Write α := do
  let some a := xs[i]? | throw "missing_field"
  return a

-- Convert canonical-to-physical order to physical-to-canonical order.
-- Reject duplicates, gaps and out-of-range indices.
def inverse (order : Array Nat) (size : Nat) : Write (Array Nat) := do
  check (order.size == size)
  let mut result := Array.replicate size size
  for i in [:size] do
    let k ← item order i
    check ((← item result k) == size)
    result := result.setIfInBounds k i
  return result

def literal (order : Array Nat) (obj : Literal) : Write Unit := do
  let k := obj.tag % 32
  let f := obj.fields
  octet obj.tag
  if obj.tag &&& 32 != 0 then return ← small (← item f 0)
  if [4, 9, 10, 12, 14, 15].contains k then align 8
  match k with
  | 2 => small (← item f 0)
  | 4 => bytes obj.bytes
  | 5 | 20 =>
    let enc ← item f 0
    let idx ← if enc > 12 then do pure (12 + (← item order (enc-12))) else pure enc
    small (4*idx + (← item f 1))
    small obj.bytes.size
    bytes obj.bytes
  | 6 =>
    octet (← item f 0)
    small (← item order (← item f 1))
  | 7 | 8 =>
    small (if k == 7 then f.size else f.size / 2)
    for id in f do small (← item order id)
  | 9 =>
    native 8 (← item f 0)
    native 8 (← item f 1)
    native 8 (← item order (← item f 2))
    native 8 (← item order (← item f 3))
    native 8 (← item f 4)
  | 10 | 12 =>
    native 8 (← item f 0)
    if k == 12 then native 8 obj.bytes.size
    bytes obj.bytes
  | 14 | 15 => for id in f do native 8 (← item order id)
  | 26 =>
    let sub ← item f 0
    small sub
    if sub == 15 then
      small (f.size/2)
      for i in [1:f.size:2] do
        small (← item order (← item f i))
        small (← item f (i+1))
  | _ => throw "unsupported_literal"

def code (order : Array Nat) (body : Body) (loc : Positions) (bits : Array Bool) : Write Unit := do
  let mut cursor := 0
  check (loc.deltas.size == bits.size)
  for i in [:bits.size] do
    let op ← item body.code cursor
    let (_, types) ← item opcodes op
    let mask := (← item body.code (cursor+1)) + (← item bits i).toNat
    let delta ← item loc.deltas i
    let flags := mask * 2 + delta.isSome.toNat
    small (op * 2 + (flags != 0).toNat)
    if flags != 0 then small flags
    if let some d := delta then small d
    cursor := cursor + 2
    for ty in types.toList do
      if ty == 'C' then continue
      let arg ← item body.code cursor
      if "HVI".contains ty then small (← item order arg) else small arg
      cursor := cursor + 1
  check (cursor == body.code.size)

def calls (order : Array Nat) (body : Body) : Write Unit := do
  let t := body.calls
  let mut i := 0
  for _ in [:body.count] do
    let mid ← item t i
    i := i + 1
    if mid == 0 then
      small 0
    else
      small ((← item order (mid-1))+1)
      let n ← item t (i+2)
      many (t.extract i (i+3))
      i := i + 3
      for _ in [:n] do
        small (← item order (← item t i))
        i := i + 1
  check (i == t.size)

def paths (order : Array Nat) (t : Array Nat) (count : Nat) : Write Unit := do
  let mut i := 0
  for _ in [:count] do
    let h ← item t i
    small h
    i := i + 1
    for _ in [:h/2] do
      small (← item order (← item t i))
      i := i + 1
  check (i == t.size)

def keywords (order : Array Nat) (f : Frame) : Write Nat := do
  if f.keywordFlags.isEmpty then return 0
  align 8
  let ids ← pos
  for id in f.keywords do native 8 (← item order id)
  let kw ← pos
  let mut n := 0
  for i in [:4] do n := n + ((← item f.keywordFlags.data i).toNat <<< (8*i))
  bytes f.keywordFlags
  native 8 ids
  native 8 (ids + 8*n)
  return kw

def record (raw : Raw) (i : Nat) (b : Body) : Write Nat := do
  let f := b.frame
  let m := f.metadata
  check (m.size == 22)
  let order := raw.layout.objectOrder
  let loc ← item raw.layout.positions i
  let nodes ← item raw.nodes i
  let start ← pos
  code order b loc (← item raw.events i)
  let length := (← pos) - start
  if !f.optional.isEmpty then align 8
  let opt ← pos
  bytes f.optional
  let kw ← keywords order f
  let info ← pos
  small nodes.deltas.size
  bytes nodes.deltas
  let locals ← pos
  for id in f.locals do small (← item order id)
  let states ← pos
  bytes f.states
  let handlers ← pos
  many f.handlers
  let ci ← pos
  calls order b
  let outer ← pos
  small f.captures.size
  for j in (← inverse (← item raw.layout.captureOrder i) f.captures.size) do
    let (id, flags) ← item f.captures j
    small (← item order id)
    small flags
  let ic ← pos
  paths order f.paths m[18]!
  let off ← pos
  many #[m[0]!, b.size, off-start, length]
  many (m.extract 1 7)
  many #[off-opt, kw, ← item order m[7]!, m[8]!, ← item order m[9]!,
         loc.first, nodes.root, loc.beginLine, loc.beginColumn, loc.endLine, loc.endColumn,
         off-info, off-locals, off-states, m[10]!, off-handlers]
  many (m.extract 11 14)
  many #[off-ci, off-outer]
  many (m.extract 14 19)
  if m[18]! > 0 then small (off-ic)
  small b.count
  many (m.extract 19 22)
  return off

def content (raw : Raw) : Write (Nat × Nat) := do
  for _ in [:48] do octet 0
  let mut offsets := #[]
  for b in raw.records do offsets := offsets.push (← record raw offsets.size b)
  align 4
  let index ← pos
  for off in offsets do native 4 off
  let order := raw.layout.objectOrder
  let mut deltas := #[]
  let mut prev := 0
  for id in (← inverse order raw.literals.size) do
    align 4
    let here ← pos
    deltas := deltas.push (here-prev)
    prev := here
    literal order (← item raw.literals id)
  let pool ← pos
  many deltas
  return (index, pool)

def header (raw : Raw) (size index pool : Nat) : Write Unit := do
  bytes "YARB".toUTF8
  let stamp := raw.layout.stamp
  for v in #[4, 1, size, 0, raw.records.length, raw.literals.size, index, pool,
             stamp / 2^32, stamp % 2^32, 0x086c] do native 4 v

end IBF.Writer

def IBF.emit (raw : Raw) : Except String Input := do
  let ((index, pool), body) ← (Writer.content raw).run ByteArray.empty
  let (_, header) ← (Writer.header raw body.size index pool).run ByteArray.empty
  return ⟨header ++ body.extract 48 body.size, raw.layout.stamp⟩
