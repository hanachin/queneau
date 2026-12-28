import Literals

/-! MRI 4.1, compile.c: ibf_dump_iseq_each. Read the physical sections in
    order. Separate source metadata but retain it until normalization.
    The parser consumes freshly compiled IBF and never loads it into a VM. -/
namespace IBF

structure Frame where
  metadata : Array Nat
  optional : ByteArray
  keywords : Array Nat
  keywordFlags : ByteArray
  locals : Array Nat
  states : ByteArray
  handlers : Array Nat
  captures : Array (Nat × Nat)
  paths : Array Nat
  deriving DecidableEq

structure Body where
  frame : Frame
  size : Nat
  count : Nat
  code : Array Nat
  calls : Array Nat
  deriving DecidableEq

structure Nodes where
  root : Nat
  deltas : ByteArray
  deriving DecidableEq

-- Only the line bit (RUBY_EVENT_LINE) lives here. All other event bits
-- are always retained in Body.code, alongside opcodes and operands.
abbrev LineEvents := Array (Array Bool)

structure Positions where
  first : Nat
  beginLine : Nat
  beginColumn : Nat
  endLine : Nat
  endColumn : Nat
  deltas : Array (Option Nat)
  deriving DecidableEq

-- Incidental layout. Both kinds of order are permutations, checked by
-- the writer. No original IBF fragments or serialized offsets live here.
structure Layout where
  stamp : Nat
  positions : Array Positions
  objectOrder : Array Nat
  captureOrder : Array (Array Nat)
  deriving DecidableEq

structure Raw where
  literals : Array Literal
  records : List Body
  layout : Layout
  nodes : Array Nodes
  events : LineEvents
  deriving DecidableEq

structure Tables where
  literals : Array Literal
  nodes : Option (Array Nodes)
  events : Option LineEvents
  deriving DecidableEq

structure Image where
  pool : Tables
  records : List Body
  deriving DecidableEq

structure Input where
  bytes : ByteArray
  stamp : Nat
  deriving DecidableEq

private def instructions (stop size : Nat) :
    Read (Array Nat × Array Bool × Array (Option Nat)) := do
  let mut bits := #[]
  let mut lines := #[]
  let mut code := #[]
  let mut words := 0
  for _ in [:(stop - (← position))] do
    if (← position) ≥ stop then break
    let head ← small
    let op := head / 2
    let some (_, types) := opcodes[op]? | throw "opcode"
    let events ← if head % 2 == 1 then small else pure 0
    if events % 2 == 1 then
      let delta ← small
      require (delta < 2^32) "line_delta"
      lines := lines.push (some delta)
    else
      lines := lines.push none
    let mask := events / 2
    bits := bits.push (mask % 2 == 1)
    code := (code.push op).push (mask - mask % 2)
    words := words + 1 + types.length
    for ty in types.toList do
      if ty == 'C' then continue
      require (ty != 'R') "builtin"
      let value ← small
      if ty == 'S' then require (value ≤ (← get).bodies) "child"
      let arg ← if "HVI".contains ty then reference value else pure value
      code := code.push arg
  atPos stop
  require (words == size) "instruction_size"
  return (code, bits, lines)

private def parameters (optional start kw : Nat) : Read (ByteArray × Array Nat × ByteArray) := do
  if optional > 0 then align 8
  atPos start
  let table ← takeBytes (if optional == 0 then 0 else 8*(optional+1))
  if kw == 0 then return (table, #[], ByteArray.empty)
  align 8
  let n ← nativeAt kw 4
  let required ← nativeAt (kw+4) 4
  let ids ← nativeAt (kw+16) 8
  let defaults ← nativeAt (kw+24) 8
  atPos ids
  require (n ≥ required && defaults == ids + 8*n && kw == defaults + 8*(n-required)) "keywords"
  let mut refs := #[]
  for _ in [:2*n-required] do refs := refs.push (← reference (← native 8))
  atPos kw
  let flags ← takeBytes 16
  let _ ← takeBytes 16
  return (table, refs, flags)

-- One zigzag-encoded 32-bit delta per opcode, even when IDs are ignored.
private def nodeIds (n : Nat) : Read ByteArray := do
  let data ← takeBytes (← small)
  let mut width := 0
  let mut count := 0
  for b in data.data do
    width := width + 1
    require (width < 5 || b ≤ 15) "node_width"
    if b < 128 then
      require (width == 1 || b > 0) "node_delta"
      width := 0
      count := count + 1
  require (width == 0 && count == n && n > 0) "node_count"
  return data

private def calls (count : Nat) : Read (Array Nat) := do
  let mut out := #[]
  for _ in [:count] do
    let mid ← small
    if mid == 0 then
      out := out.push 0
    else
      out := out.push ((← reference (mid-1)) + 1)
      let flags ← small
      let argc ← small
      let keys ← small
      out := out ++ #[flags, argc, keys] ++ (← refs keys)
  return out

private def constants (count : Nat) : Read (Array Nat) := do
  let mut out := #[]
  for _ in [:count] do
    let head ← small
    require (head ≥ 2) "constant"
    out := (out.push head) ++ (← refs (head / 2))
  return out

-- MRI can emit an empty, reversed ensure range when it lays out
-- several returns (rdoc/parser/ruby.rb, visit_def_node). Preserve all
-- six fields in their original order, even for the unreachable row.
def handlerBounds (bodies size child kind start stop cont : Nat) : Bool :=
  decide (child ≤ bodies ∧ start ≤ size ∧ stop ≤ size ∧ cont ≤ size ∧
    (start ≤ stop ∨ (kind = 5 ∧ 0 < child)))

theorem reversed_ensure {n size child kind start stop cont : Nat}
    (valid : handlerBounds n size child kind start stop cont = true) (rev : stop < start) :
    kind = 5 ∧ 0 < child ∧ child ≤ n ∧ start ≤ size ∧ stop ≤ size ∧ cont ≤ size ∧
      ∀ pc : Nat, ¬ (start < pc ∧ pc ≤ stop) := by
  simp only [handlerBounds, decide_eq_true_eq] at valid
  obtain ⟨bound,a,b,c,h⟩ := valid
  obtain ⟨k,i⟩ := h.resolve_left (Nat.not_le_of_lt rev)
  exact ⟨k,i,bound,a,b,c,fun _ pair => Nat.not_lt_of_ge (Nat.le_of_lt rev)
    (Nat.lt_of_lt_of_le pair.1 pair.2)⟩

private def record (off limit : Nat) : Read (Body × Positions × Nodes × Array Bool) := do
  let start ← position
  require (start < off && off < limit) "body"
  seek off limit
  let f ← values 36
  let ic ← if f[35]! == 0 then pure 0 else small
  let ci ← small
  let tail ← values 3
  let next ← position
  require (tail[2]! ≤ 1) "parser"
  for i in [26, 27, 28] do require (f[i]! ≤ (← get).bodies) "iseq_reference"
  for i in [2, 10, 21, 22, 23, 25, 29, 30] do require (f[i]! ≤ off-start) "relative"
  require (f[2]! == off-start && f[3]! ≤ off-start) "code_offset"
  seek start off
  let (code, bits, lines) ← instructions (start + f[3]!) f[1]!
  let (optional, keywords, flags) ← parameters f[7]! (off-f[10]!) f[11]!
  atPos (off-f[21]!)
  let ids ← nodeIds bits.size
  atPos (off-f[22]!)
  let localIds ← values f[32]!
  atPos (off-f[23]!)
  let states ← takeBytes (off - f[25]! - (← position))
  -- iseq.h uses two bits per local except for the shared rescue table.
  require (states.size == (localIds.size + 3) / 4 ||
           (localIds.size == 1 && states.isEmpty)) "local_states"
  atPos (off-f[25]!)
  let handlers ← values (6*f[24]!)
  for j in [:f[24]!] do
    let k := 6*j
    require (handlerBounds (← get).bodies f[1]! handlers[k]! handlers[k+1]! handlers[k+2]!
             handlers[k+3]! handlers[k+4]!) "handler"
  atPos (off-f[29]!)
  let callTable ← calls ci
  atPos (off-f[30]!)
  let count ← small
  let mut captures := #[]
  for _ in [:count] do
    let key ← small
    captures := captures.push (key, ← small)
  if f[35]! > 0 then atPos (off-ic)
  let paths ← constants f[35]!
  atPos off
  let locals ← localIds.mapM reference
  let path ← reference f[12]!
  let label ← reference f[14]!
  -- Separate first line and the four code coordinates. Keep type, parameter
  -- flags, location identities, parent links, caches, stack and parser.
  let metadata := #[f[0]!] ++ f.extract 4 10 ++ #[path, f[13]!, label] ++
    #[f[24]!] ++ f.extract 26 29 ++ f.extract 31 36 ++ tail
  seek next limit
  let frame := Frame.mk metadata optional keywords flags locals states handlers captures paths
  let pos : Positions := ⟨f[15]!, f[17]!, f[18]!, f[19]!, f[20]!, lines⟩
  return (⟨frame, f[1]!, ci, code, callTable⟩, pos, ⟨f[16]!, ids⟩, bits)

private def resolve (b : Body) : Read (Body × Array Nat) := do
  let entries ← b.frame.captures.mapM fun (id, flags) => do
    return (← reference id, flags)
  let sorted := entries.zipIdx.qsort (fun (a,_) (b,_) => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  let captures := sorted.map Prod.fst
  return ({b with frame := {b.frame with captures}}, sorted.map Prod.snd)

private def readRaw (stamp : Nat) : Read Raw := do
  let h ← header stamp
  seek h.index h.pool
  let mut offsets := #[]
  for _ in [:h.count] do offsets := offsets.push (← native 4)
  seek 48 h.index
  let mut records := #[]
  let mut positions := #[]
  let mut nodes := #[]
  let mut events := #[]
  for off in offsets do
    let (b, pos, ids, bits) ← record off h.index
    records := records.push b
    positions := positions.push pos
    nodes := nodes.push ids
    events := events.push bits
  align 4
  atPos h.index
  let resolved ← records.mapM resolve
  let pool ← literals h
  let layout : Layout := ⟨stamp, positions, (← get).order, resolved.map Prod.snd⟩
  return ⟨pool, (resolved.map Prod.fst).toList, layout, nodes, events⟩

private def readFields (input : Input) : Except String Raw :=
  (readRaw input.stamp).run' {
    bytes := input.bytes, pos := 0, stop := input.bytes.size, bodies := 0, objects := 0
  }

-- These are the only two permutations removed by normalization. In
-- particular, slot zero is fixed, even when other objects move.
private def permutation (a : Array Nat) (size : Nat) : Bool :=
  a.toList.mergeSort (· ≤ ·) == List.range size

private def checkOrder (r : Raw) : Bool :=
  r.layout.objectOrder[0]? == some 0 &&
  permutation r.layout.objectOrder r.literals.size &&
  r.layout.captureOrder.size == r.records.length &&
  (r.layout.captureOrder.toList.zip r.records).all fun (order, b) =>
    permutation order b.frame.captures.size

def Orders (r : Raw) : Prop :=
  r.layout.objectOrder[0]? = some 0 ∧
  r.layout.objectOrder.toList.Perm (List.range r.literals.size) ∧
  r.layout.captureOrder.size = r.records.length ∧
  ∀ entry ∈ r.layout.captureOrder.toList.zip r.records,
    entry.1.toList.Perm (List.range entry.2.frame.captures.size)

private theorem permutation_sound {a : Array Nat} {n : Nat} (h : permutation a n) :
    a.toList.Perm (List.range n) := by
  have eq : a.toList.mergeSort (· ≤ ·) = List.range n := eq_of_beq h
  rw [← eq]
  exact (List.mergeSort_perm _ _).symm

def read (input : Input) : Except String Raw := do
  let r ← readFields input
  if checkOrder r then return r else throw "permutation"

theorem read_orders {x : Input} {r : Raw} (h : read x = .ok r) : Orders r := by
  cases hr : readFields x with
  | error => simp [read, hr, bind, Except.bind] at h
  | ok a =>
    by_cases good : checkOrder a
    · simp [read, hr, good, bind, Except.bind, pure, Except.pure] at h
      subst r
      simp only [checkOrder, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at good
      exact ⟨good.1.1.1, permutation_sound good.1.1.2, good.1.2,
        fun entry mem => permutation_sound (good.2 entry mem)⟩
    · simp [read, hr, good, bind, Except.bind] at h

end IBF
