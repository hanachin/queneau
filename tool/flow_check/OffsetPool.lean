import SiteSeries

/-! A computed endpoint can become a constant in a frozen Range.
    Propose slots from expressions and literals in this very IBF.
    Hints do not authorize edits. Site.slots checks relocation back
    against every original record, including all unrelated uses. -/
namespace Site.Offsets
open Flow Flow.Machine

def enabled (args : List String) := args.contains "array-index"
def measures := ["length","size","count"]

def immediate (x : Int) : IBF.Literal :=
  ⟨245,#[((2*x+1) % (2^64 : Int)).toNat],ByteArray.empty⟩

private def number (v : IBF.Literal) : Option Int := do
  let ⟨245,words,bs⟩ := v | none
  let [x] := words.toList | none
  guard (bs.isEmpty && x % 2 == 1)
  return Linear.signed x / 2

-- 0 and 1 can be instructions of their own instead of pool entries.
def extra (args : List String) (p : Pool) : Pool := Id.run do
  let mut extra := Exchange.extra args #[]
  for method in "-" :: measures do
    let sym := symbol method
    unless extra.contains sym do extra := extra.push sym
  let values := 0 :: 1 :: p.toList.filterMap number
  let ints := ((values.flatMap fun v => [v,-v]).filter (fun x => x != -1 && x < 2^62)).eraseDups
  return extra ++ ((ints.mergeSort (· ≤ ·)).map immediate).toArray

abbrev Key := Int × Int × Bool

def literal (p : Pool) (v : IBF.Literal) : Option Key := do
  guard (v.tag == 73 && v.bytes.isEmpty)
  let [0,3,a,b,flag] := v.fields.toList | none
  guard (flag ≤ 1)
  let start ← number (← p[a]?)
  let stop ← p[b]?
  -- Inclusive -1 and nil form an adjacent pair for endless-slice.
  if flag == 0 && stop = nilValue then return (start,-1,true)
  let finish ← number stop
  guard (finish < 0)
  return (start,finish,flag == 0)

def measure (p : Pool) (l : Label) : Bool := Id.run do
  let ⟨"send",0,[.call (i+1) flags 0 [],.word 0]⟩ := l | return false
  return [16,20,28].contains flags && measures.any fun name => decide (p[i]? = some (symbol name))

def minus (p : Pool) (l : Label) : Bool := Id.run do
  let ⟨"send",0,[.call (i+1) 16 1 [],.word 0]⟩ := l | return false
  return decide (p[i]? = some (symbol "-"))

-- start, receiver, measure, k, subtraction, newrange
private def candidate (p : Pool) (a : Body) (j : Nat) : Option Key := do
  let ⟨"newrange",0,[.word flag]⟩ := (← a.code[j]?).label | none
  guard (flag ≤ 1 && j ≥ 5)
  guard (minus p (← a.code[j-1]?).label && measure p (← a.code[j-3]?).label)
  let k ← Exchange.immediate p (← a.code[j-2]?).label
  guard (k > 0)
  let i ← Reads.startOf p a (j-3) false
  guard (i > 0)
  let start ← Exchange.immediate p (← a.code[i-1]?).label
  return (start,-k,flag == 0)

def ranges (p : Pool) (bodies : Array Body) (fixed : Pool) : Pool := Id.run do
  let mut keys := p.toList.filterMap (literal p)
  for a in bodies do
    for j in [:a.code.size] do
      if let some key := candidate p a j then keys := key :: keys
  let mut result := #[]
  for (start,stop,incl) in keys.eraseDups.mergeSort (fun a b =>
      a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && (!a.2.2 || b.2.2))))) do
    let some i := fixed.findIdx? (fun v => decide (v = immediate start)) | continue
    let some j := fixed.findIdx? (fun v => decide (v = immediate stop)) | continue
    let value : IBF.Literal := ⟨73,#[0,3,i,j,if incl then 0 else 1],ByteArray.empty⟩
    result := result.push value
    if incl && stop == -1 then result := result.push (withStop value nilValue)
  return result

def project (args : List String) (a : IBF.Raw) : Option Image := do
  if !enabled args then image a (Exchange.extra args a.literals)
  else
    let p := a.literals
    let fixed := extra args p
    let original ← a.records.toArray.mapM (program (Array.range p.size))
    image a fixed (ranges p original (atoms ++ fixed))

end Site.Offsets
