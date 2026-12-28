import GuardIBF
import LiteralIndex

/-! Comparison of single-entry instruction intervals. Compile both versions
    with specialized_instruction=false so send has a uniform CS operand.
    Keep exception ranges, entry PCs, flags, slots and nested ISeq references.
    Everything except the selected interval has to compare in full. -/
namespace Site
open Flow

abbrev Pool := Array IBF.Literal
def symbol (s : String) : IBF.Literal := ⟨84, #[2,1], s.toUTF8⟩
def blank : IBF.Literal := ⟨69, #[1,1], ByteArray.empty⟩

-- A fixed slot does not erase any use of a literal. All references,
-- including nested objects and method IDs, are relocated below.
def minusOne : IBF.Literal := ⟨245, #[2^64 - 1], ByteArray.empty⟩
def nilValue : IBF.Literal := ⟨241, #[4], ByteArray.empty⟩
def atoms : Pool :=
  (#["new","raise","==","<",">","zero?","negative?","positive?","+","to_s",
     "$0","$PROGRAM_NAME","has_key?","key?","[]","!","nil?","!=","==="]).map symbol ++ #[minusOne,nilValue,blank]

def atomId (v : IBF.Literal) := atoms.findIdx (fun x => decide (x = v))

-- Frozen, inclusive ranges with a small integer start. Distinguish the
-- two stops, even when the same range is used outside a slice.
def sliceStop (p : Pool) (v : IBF.Literal) : Option Bool := do
  guard (v.tag == 73 && v.bytes.isEmpty)
  let [0,3,a,b,0] := v.fields.toList | none
  let ⟨245,raw,_⟩ ← p[a]? | none
  guard (raw.size == 1 && (← raw[0]?) % 2 == 1)
  let stop ← p[b]?
  if stop = minusOne then return false
  guard (stop = nilValue)
  return true

def withStop (v stop : IBF.Literal) : IBF.Literal :=
  {v with fields := v.fields.setIfInBounds 3 (atomId stop)}

def relocate (ids : Array Nat) (v : IBF.Literal) : Option IBF.Literal := do
  if v.tag &&& 32 != 0 then return v
  let kind := v.tag % 32
  let mut f := v.fields
  for i in [:f.size] do
    let x ← f[i]?
    if [5,20].contains kind && i == 0 && x > 12 then
      f := f.setIfInBounds i (12 + (← ids[x-12]?))
    if [7,8,14,15].contains kind || (kind == 6 && i == 1) ||
        (kind == 9 && (i == 2 || i == 3)) || (kind == 26 && i % 2 == 1) then
      f := f.setIfInBounds i (← ids[x]?)
  return {v with fields := f}

-- Only build a composite key from the exact slots of its children.
-- Never compare a raw Range or Array index to a relocated index.
def composite (p : Pool) (fixed : LiteralIndex.Index) (lit : IBF.Literal) : Option IBF.Literal := do
  guard lit.bytes.isEmpty
  let index := fun (i : Nat) => p[i]?.bind (LiteralIndex.find fixed)
  if lit.tag == 199 then return {lit with fields := ← lit.fields.mapM index}
  guard (lit.tag == 73)
  let [0,3,a,b,flag] := lit.fields.toList | none
  return {lit with fields := #[0,3,← index a,← index b,flag]}

def compositeSlot (p : Pool) (fixed : LiteralIndex.Index) (offset : Nat) (keys : Pool)
    (lit : IBF.Literal) : Option Nat := do
  guard (!keys.isEmpty)
  let key ← composite p fixed lit
  return offset + (← keys.findIdx? (fun v => decide (v = key)))

-- Recheck the entire map against the finished graph. In particular
-- a generated slot cannot change an unrelated use of a Range.
def preserves (p q : Pool) (ids : Array Nat) : Bool :=
  ids.size == p.size && (List.range p.size).all fun i =>
    ((p[i]?).bind (relocate ids)).any fun v => decide ((ids[i]?).bind (q[·]?) = some v)

theorem preserves_at {p q : Pool} {ids : Array Nat} (ok : preserves p q ids)
    {i : Nat} {v : IBF.Literal} (src : p[i]? = some v) :
    ∃ j x, ids[i]? = some j ∧ relocate ids v = some x ∧ q[j]? = some x := by
  have lt := (Array.getElem?_eq_some_iff.mp src).choose
  simp only [preserves,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have found := ok.2 i lt
  simp [src,Option.any_eq_true,Option.bind_eq_some_iff] at found
  obtain ⟨x,r,j,h,b⟩ := found
  exact ⟨j,x,h,r,b⟩

-- Reserve both alternatives for each eligible literal range. Their
-- indices are distinct. Only a checked [] window can exchange them.
def slots (p : Pool) (extra keys : Pool := #[]) : Option (Array Nat × Pool) := do
  let fixed := atoms ++ extra
  let reserved := fixed ++ keys
  let names := LiteralIndex.make fixed
  let mut ids := #[]
  let mut rest := #[]
  let mut seen : Std.HashSet Nat := ∅
  let mut ranges := #[]
  for lit in p do
    let candidate := (LiteralIndex.find names lit).orElse fun _ =>
      compositeSlot p names fixed.size keys lit
    -- Only the first matching array or range occupies the common
    -- composite slot. Further copies stay in distinct ordinary slots
    -- in their original order. Never alias two object references.
    let id := candidate.filter fun i => i < fixed.size || !seen.contains i
    if let some i := id then
      guard (!seen.contains i)
      seen := seen.insert i
      ids := ids.push i
    else if let some endless := sliceStop p lit then
      ranges := ranges.push rest.size
      ids := ids.push (reserved.size + rest.size + (if endless then 1 else 0))
      rest := (rest.push lit).push lit
    else
      ids := ids.push (reserved.size + rest.size)
      rest := rest.push lit
  let mut pool ← rest.mapM (relocate ids)
  for i in ranges do
    let v ← pool[i]?
    pool := pool.setIfInBounds i (withStop v minusOne)
    pool := pool.setIfInBounds (i+1) (withStop v nilValue)
  let out := reserved ++ pool
  guard (keys.isEmpty || preserves p out ids)
  return (ids,out)

structure Op where
  label : Label
  pc : Nat
  dest : Option Nat
  deriving DecidableEq

structure Body where
  outer : Array Nat
  frame : IBF.Frame
  code : Array Op
  size : Nat
  deriving DecidableEq

def paths (xs : Array Nat) : Option (Array (Nat × Array Nat)) := do
  let mut out := #[]
  let mut i := 0
  for _ in [:xs.size] do
    if i == xs.size then break
    let n ← xs[i]?
    let stop := i+1+n/2
    guard (n ≥ 2 && stop ≤ xs.size)
    out := out.push (n%2,xs.extract (i+1) stop)
    i := stop
  return out

def frame (ids : Array Nat) (f : IBF.Frame) : Option IBF.Frame := do
  let ref := fun (i : Nat) => ids[i]?
  let mut info := f.metadata
  for i in [7,9] do info := info.setIfInBounds i (← ref (← info[i]?))
  let mut table := #[]
  for (root,seq) in ← paths f.paths do
    table := (table.push (2*seq.size+root)) ++ (← seq.mapM ref)
  let captures ← f.captures.mapM fun (i,v) => do pure (← ref i,v)
  let locals ← f.locals.mapM ref
  let keywords ← f.keywords.mapM ref
  return {f with metadata := info, paths := table, locals, keywords, captures := captures.qsort (fun a b => a.1 < b.1)}

-- The contextual rules may relocate handler entries. Keep their original
-- domain. Exact IBF comparison can also read reversed ensure intervals.
def orderedHandlers : List Nat → Bool
  | [] => true
  | _ :: _ :: start :: stop :: _ :: _ :: rest =>
    decide (start ≤ stop) && orderedHandlers rest
  | _ => false

-- Preserve the full table, including inactive reversed ensure rows.
-- Callers which edit ranges must still check their own domain.
def decodeBody (allowEmptySlots : Bool) (ids : Array Nat) (b : IBF.Body) : Option Body := do
  let mut code := #[]
  let mut i := 0
  let mut j := 0
  let mut pc := 0
  let mut calls := 0
  for _ in [:b.size] do
    if i == b.code.size then break
    let (name,types) ← IBF.opcodes[← b.code[i]?]?
    let event ← b.code[i+1]?
    i := i + 2
    let mut args := #[]
    let mut dst := none
    let next := pc + 1 + types.length
    for t in types.toList do
      if t == 'C' then
        calls := calls + 1
        let mid ← b.calls[j]?
        j := j + 1
        if mid == 0 then
          args := args.push (Operand.call 0 0 0 [])
        else
          let flags ← b.calls[j]?
          let argc ← b.calls[j+1]?
          let n ← b.calls[j+2]?
          j := j + 3
          let keys ← (b.calls.extract j (j+n)).mapM fun k => ids[k]?
          args := args.push (.call ((← ids[mid-1]?) + 1) flags argc keys.toList)
          j := j+n
      else
        let val ← b.code[i]?
        i := i+1
        if t == 'O' then
          guard dst.isNone
          let target := (next : Int) + Linear.signed val
          guard (0 ≤ target && target ≤ (b.size : Int))
          dst := some target.toNat
        else
          let v ← if "IVH".contains t then ids[val]? else some val
          args := args.push (.word v)
    code := code.push (Op.mk ⟨name,event,args.toList⟩ pc dst)
    pc := next
  guard (i == b.code.size && pc == b.size)
  -- MRI may reserve more slots than there are C operands, for example
  -- after specializing newarray + send. The frame checker also requires
  -- the two complete original tables and counts to agree.
  if allowEmptySlots then
    guard (calls ≤ b.count && j + (b.count-calls) == b.calls.size &&
      (b.calls.extract j b.calls.size).all (· == 0))
  else
    guard (j == b.calls.size && calls == b.count)
  return ⟨#[], ← frame ids b.frame, code, pc⟩

def program (ids : Array Nat) (b : IBF.Body) : Option Body := do
  guard (orderedHandlers b.frame.handlers.toList)
  decodeBody false ids b

structure Image where
  pool : Pool
  bodies : Array Body
  -- Recovery data only. The semantic instruction at each private
  -- cache site is independent of where MRI started numbering it.
  cacheKeys : Array (Option Nat) := #[]
  deriving DecidableEq

def rawImage (pool : Pool) (bodies : Array Body) : Image := {pool, bodies}

def linkBodies (bodies : Array Body) (pool : Pool) : Option Image := do
  let linked ← bodies.mapM fun b => do
    match b.frame.metadata[11]? with
    | some (i+1) => return {b with outer := (← bodies[i]?).frame.locals}
    | _ => return b
  return rawImage pool linked

def buildImage (a : IBF.Raw) (ids : Array Nat) (pool : Pool) : Option Image := do
  linkBodies (← a.records.toArray.mapM (program ids)) pool

def image (a : IBF.Raw) (extra keys : Pool := #[]) : Option Image := do
  let (ids,pool) ← slots a.literals extra keys
  buildImage a ids pool

-- A lexical refinement can change the dispatch of a seemingly
-- built-in operation. A symbol literal named :using is harmless.
def Image.invokes (a : Image) (name : String) : Bool :=
  a.bodies.any fun b => b.code.any fun op =>
    op.label.operands.any fun operand => match operand with
    | .call (i+1) .. => (a.pool[i]?).any (fun v => decide (v = symbol name))
    | _ => false

def mayRefine (a : IBF.Raw) : Bool :=
  a.literals.any (fun v => decide (v = symbol "using")) &&
    ((image a).map (·.invokes "using")).getD true

-- Map all destinations to the common code with one atomic interval.
-- An interior entry (including a rescue or optional argument) is fatal.
structure Span where
  first : Nat
  stop : Nat

def Span.map (s : Span) (pc : Nat) : Option Nat :=
  if pc ≤ s.first then some pc else
  if pc < s.stop then none else some (s.first + 1 + (pc - s.stop))

def addresses (s : Span) (f : IBF.Frame) : Option IBF.Frame := do
  let mut hs := f.handlers
  for i in [:hs.size] do
    if [2,3,4].contains (i%6) then hs := hs.setIfInBounds i (← s.map (← hs[i]?))
  guard (f.optional.size % 8 == 0)
  let mut opt := ByteArray.empty
  for i in [:f.optional.size/8] do
    let mut pc := 0
    for j in [:8] do pc := pc + f.optional[8*i+j]!.toNat * 256^j
    let addr ← s.map pc
    for j in [:8] do opt := opt.push (addr / 256^j).toUInt8
  return {f with handlers := hs, optional := opt}

structure Context where
  frame : IBF.Frame
  before : Array Op
  after : Array Op
  size : Nat
  deriving DecidableEq

inductive Marker where
  | site | value | guarded | conditional | fallthrough
  | testAt (offset : Nat)
  deriving DecidableEq

def Marker.branch (start stop : Nat) : Marker → Option Nat
  | .conditional => some (stop-1)
  | .testAt k => some (start+k)
  | _ => none

-- Check additional edges separately at their original PCs. A reachable
-- nil exit must link the destinations and preserve the interrupt context.
def Marker.separate (start i : Nat) : Marker → Bool
  | .fallthrough => true
  | .testAt k => start+k != i
  | _ => false

def context (b : Body) (start stop : Nat) (mark : Marker) : Option Context := do
  guard (start < stop && stop ≤ b.code.size)
  let s : Span := ⟨(← b.code[start]?).pc, (b.code[stop]?.map Op.pc).getD b.size⟩
  let mut kept := #[]
  for i in [:b.code.size] do
    let item ← b.code[i]?
    guard (item.label.opcode != "opt_case_dispatch")
    if start ≤ i && i < stop then
      guard (item.dest.isNone || (mark == .guarded && item.dest == some s.stop) ||
        (mark.branch start stop == some i) || mark.separate start i)
    else
      let dst ← item.dest.mapM s.map
      kept := kept.push {item with pc := ← s.map item.pc, dest := dst}
  return ⟨← addresses s b.frame, kept.extract 0 start, kept.extract start kept.size, ← s.map b.size⟩

def collapse (b : Body) (start stop : Nat) (mark : Marker := .site) : Option Body := do
  let c ← context b start stop mark
  let name := if mark == .value then "checked-value" else "checked-site"
  let first := (← b.code[start]?).pc
  let dest ← (mark.branch start stop).mapM fun i => do
    guard (start ≤ i && i < stop)
    let s : Span := ⟨first,(b.code[stop]?.map Op.pc).getD b.size⟩
    s.map (← (← b.code[i]?).dest)
  let op : Op := ⟨⟨name,0,[]⟩,first,dest⟩
  return ⟨b.outer,c.frame,c.before.push op ++ c.after,c.size⟩

-- The only derived field allowed to vary after collapsing a site.
def equivalent (a b : Body) (extra : Nat) : Bool :=
  let x := a.frame.metadata[19]?.getD 0
  let y := b.frame.metadata[19]?.getD 0
  x > 0 && y > 0 && x ≤ y+extra && y ≤ x+extra &&
    decide ({a with frame := {a.frame with metadata := a.frame.metadata.setIfInBounds 19 y}} = b)

end Site
