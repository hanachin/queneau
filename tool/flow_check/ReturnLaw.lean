import CallContracts

/-! An explicit postcondition on the normal return of a retained
    call. The method, number of positional arguments
    and block form must agree with the declaration. -/
namespace ReturnLaw
open Flow Flow.Machine Contracts

-- Bare names keep their original meaning. Reserve '/' as a separator
-- even for methods dynamically defined with non-identifier names.
def key (name : String) (n block : Nat) : String :=
  if block != 0 then name ++ "/" ++ toString n ++ "/block"
  else if n != 0 then name ++ "/" ++ toString n else name

def simple (flags n block : Nat) : Bool :=
  if block != 0 then [0,4].contains flags
  else if n != 0 then [16,20].contains flags
  else [16,20,28].contains flags

def method (p : Pool) (i : Nat) : Option String := do
  let lit ← p[i]?
  guard (lit.tag == 84 && lit.fields == #[2,1])
  let name ← String.fromUTF8? lit.bytes
  guard (!name.isEmpty && (!name.contains '/' || name == "/") && !name.contains ':')
  return name

def target (p : Pool) (i flags n block : Nat) : Option String := do
  guard (simple flags n block)
  return key (← method p i) n block

-- VM_CALL_ARGS_BLOCKARG passes an extra stack value (possibly nil).
-- It cannot authorize a repeated read or a literal child ISeq. Retain
-- the exact send and all evaluation of the block argument on both sides.
def retained (p : Pool) (i flags n block : Nat) : Option String := do
  if flags == 2 || flags == 6 then
    guard (block == 0)
    return (← method p i) ++ "/" ++ toString n ++ "/blockarg"
  target p i flags n block

def matchesCall (p : Pool) (name : String) (op : Label) : Bool :=
  match op with
  | ⟨"opt_send_without_block",_,[.call (i+1) f n []]⟩ =>
    decide (target p i f n 0 = some name)
  | ⟨"send",_,[.call (i+1) f n [],.word block]⟩ =>
    decide (retained p i f n block = some name)
  | _ => false

-- The child reference uses a one-based index in IBF.
def literalBlock : Label → Option Nat
  | ⟨"send",_,[.call _ _ _ _,.word (i+1)]⟩ => some i
  | _ => none

def parse (entry : String) : Option (String × Return) := do
  let [post, name] := entry.splitOn ":" | none
  guard (!name.isEmpty)
  match post with
  | "non-false" => return (name,.nonFalse)
  | "non-nil" => return (name,.nonNil)
  | "truthy" => return (name,.truthy)
  | _ => none

def Promised {H : Type} (p : Pool) (rt : Runtime H) (name : String) (given : Return) :=
  ∀ op s t, matchesCall p name op → (step p rt op s).2 = .take 0 t →
    ∃ v rest, t.stack = v :: rest ∧ given.info.ok v

theorem implies {H : Type} {p : Pool} {rt : Runtime H} {name : String} {given : Return}
    {need : Need} {g : Graph} (matched : matchesCall p name need.label)
    (covers : given.covers need.result) (law : Promised p rt name given) (s : State H) :
    Requires p g need rt s := by
  intro before after _ returned
  obtain ⟨v, rest, h, ok⟩ := law _ _ _ matched returned
  exact ⟨v,rest,h,(Contracts.covers_iff _ _).mp covers v ok⟩

def Accepted (a b : IBF.Raw) (args : List String) : Prop :=
  ∃ r name given, Evidence a b r ∧
    (name,given) ∈ args.filterMap parse ∧ matchesCall a.literals name r.need.label ∧
    given.covers r.need.result

def check (a b : IBF.Raw) (args : List String) : Option (PLift (Accepted a b args)) := do
  guard (a.records.length == b.records.length && a.literals = b.literals)
  let idx := (a.records.zip b.records).findIdx (fun (u,v) => decide (u ≠ v))
  let x ← a.records[idx]?
  let y ← b.records[idx]?
  guard (!GuardIBF.guarded a.literals x y)
  let ⟨r,proof⟩ ← provePair a b idx
  -- The isolated-graph checker has no access to the block's body.
  -- Literal blocks require the linked image check in Site.Exec.
  guard (literalBlock r.need.label).isNone
  for pair in (args.filterMap parse).attach do
    let name := pair.val.1
    let given := pair.val.2
    if ok : matchesCall a.literals name r.need.label ∧ given.covers r.need.result then
      return ⟨⟨r,name,given,proof,pair.property,ok⟩⟩
  none

-- Contracts.provePair isolates one record. For a batch keep the original
-- literal pool, and demand a separate proof at each changed index.
def isolated (a : IBF.Raw) (i : Nat) (y : IBF.Body) :=
  {a with records := a.records.set i y}

def batch (a b : IBF.Raw) (args : List String) : Bool :=
  decide (a.literals = b.literals ∧ a.records.length = b.records.length ∧ a.records ≠ b.records) &&
    (a.records.zip b.records).zipIdx.all fun ((x,y),i) =>
      decide (x = y) || (check a (isolated a i y) args).isSome

def verify (args : List String) (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.decode left
  let b ← IBF.decode right
  if batch a b args then
    return some ((a.records.zip b.records).filter (fun (x,y) => decide (x ≠ y))).length
  return none

theorem binary {args : List String} {left right : IBF.Input} {n : Nat}
    (ok : verify args left right = .ok (some n)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧ a.records ≠ b.records ∧
      ∀ x y i, ((x,y),i) ∈ (a.records.zip b.records).zipIdx →
        x = y ∨ Accepted a (isolated a i y) args := by
  cases hl : IBF.decode left <;> cases hr : IBF.decode right <;>
    simp [verify, hl, hr, bind, Except.bind, pure, Except.pure] at ok
  rename_i a b
  by_cases h : batch a b args
  · simp only [batch,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine ⟨a,b,rfl,rfl,h.1.1,h.1.2.1,h.1.2.2,?_⟩
    intro x y i atIndex
    have accepted := h.2 _ atIndex
    simp only [Bool.or_eq_true,decide_eq_true_eq] at accepted
    rcases accepted with eq | someProof
    · exact .inl eq
    obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp someProof
    exact .inr proof.down
  · simp [h] at ok

end ReturnLaw
