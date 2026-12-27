import SiteReads

/-! Identify a retained call by its exact argument list. MRI counts
    keyword values in argc. A block ISeq lives in a separate operand.
    The optional receiver names an exact constant path including its root marker.
    A candidate name is only a hint until the actual receiver has been
    proved to reach the call under its arguments. -/
namespace Site.Identity
open Flow

def component (s : String) :=
  !s.isEmpty && !s.contains ':' && !s.contains '.' && !s.contains '/' && !s.contains '='

def constantPath (s : String) : Bool :=
  let path := if s.startsWith "::" then s.drop 2 else s
  (path.splitOn "::").all component

inductive Scalar where
  | yes | no | absent
  deriving DecidableEq, Repr

def Scalar.value : Scalar → Machine.Value
  | .yes => .bool true
  | .no => .bool false
  | .absent => .nil

def Scalar.name : Scalar → String
  | .yes => "true"
  | .no => "false"
  | .absent => "nil"

structure Signature where
  owner : Option String
  method : String
  positional : Nat
  keywords : List String
  block : Bool
  -- Depth zero is the last keyword, immediately above all the others.
  fixed : List (Nat × Scalar)
  deriving DecidableEq, Repr

namespace Signature

def size (q : Signature) := q.positional + q.keywords.length

def decorated (q : Signature) : List String :=
  (q.keywords.reverse.zipIdx.map fun (key,d) =>
    match q.fixed.find? (·.1 == d) with
    | some (_,v) => key ++ "=" ++ v.name
    | none => key).reverse

def name (q : Signature) :=
  (q.owner.map (· ++ ".")).getD "" ++ q.method ++ "/" ++ toString q.positional ++
    (if q.block then "/block" else "") ++
    (if q.keywords.isEmpty then "" else "/kw/" ++ String.intercalate "/" q.decorated)

def base (q : Signature) := {q with fixed := []}

def valid (q : Signature) :=
  q.fixed.all (fun e => decide (e.1 < q.keywords.length)) &&
    decide (q.fixed.map Prod.fst).Nodup

-- Read possible restrictions from a declaration, then reconstruct
-- its full spelling from the call. Never use a prefix as evidence.
def specialize (q : Signature) (decl : String) : Option Signature := do
  if decl == q.name then return q
  let [_,keys] := decl.splitOn "/kw/" | none
  let fixed := (keys.splitOn "/").reverse.zipIdx.filterMap fun (key,i) => do
    let [_,v] := key.splitOn "=" | none
    return (i,← [Scalar.yes,.no,.absent].find? (·.name == v))
  let result := {q with fixed}
  guard (result.valid && result.name == decl)
  return result

-- Do not confuse implicit sends, splats, delegation or a dynamic
-- block argument with an explicit send to a named receiver.
def read (p : Pool) (owner : Option String) (l : Label) : Option Signature := do
  let ⟨"send",_,[.call (i+1) flags n keys,.word child]⟩ := l | none
  let direct := if !keys.isEmpty then 32 else if child != 0 then 0 else 16
  guard (flags == direct || (owner.isNone && (flags == direct + 4 ||
    (n == 0 && direct == 16 && flags == 28))))
  let method ← sym p i
  let keywords ← keys.mapM (sym p)
  guard (keywords.length ≤ n && component method && keywords.all component &&
    owner.all constantPath && decide keywords.Nodup)
  return ⟨owner,method,n-keywords.length,keywords,child != 0,[]⟩

def path (p : Pool) (b : Body) (l : Label) : Option String := do
  let raw ← pathName p b l
  guard (constantPath raw)
  return raw

def candidate (p : Pool) (b : Body) (i : Nat) (l : Label) : Option Signature := do
  let site ← read p none l
  let start ← Methods.argumentStart b i site.size
  guard (0 < start)
  let owner ← path p b (← b.code[start-1]?).label
  read p (some owner) l

-- A straight argument interval need not exist. Propose a nearby
-- constant, then rely on the independent, all-predecessor check.
def suggest (p : Pool) (b : Body) (i : Nat) (l : Label) : Option Signature := do
  if let some exact := candidate p b i l then return exact
  for j in [:i] do
    if let some owner := path p b (← b.code[i-j-1]?).label then
      return ← read p (some owner) l
  none

-- Prefer a matching specialization when several clauses have the
-- same shape. This is a search hint, never the proof about the stack.
def plausible (q : Signature) (p : Pool) (b : Body) (i : Nat) :=
  q.fixed.all fun (depth,v) =>
    let lit := do
      let j ← Methods.argumentStart b i depth
      guard (0 < j)
      Methods.constant p (← b.code[j-1]?).label
    lit.all (fun z => decide (z = v.value))

theorem exact_size {p : Pool} {owner : Option String} {l : Label} {q : Signature}
    (ok : read p owner l = some q) :
    ∃ i flags keys block, l.operands = [.call (i+1) flags q.size keys,.word block] ∧
      keys.mapM (sym p) = some q.keywords ∧ q.owner = owner ∧ q.block = (block != 0) := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i _ i flags n keys child
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,names,eq,test,rfl⟩ := ok
  refine ⟨i,flags,keys,child,?_,eq,rfl,rfl⟩
  simp [size,Nat.sub_add_cancel test.1]

end Signature
end Site.Identity
