import BodyReach

/-! Reaching definitions. Prove slot properties at a read by proving
    properties of the values produced at every contributing assignment.
    Require neither a return value on an exceptional path nor a claim
    about arbitrary, unrelated calls of the same method. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

def before (b : Body) (pc : Nat) := b.code.find? fun op => nextPC op == pc

-- This search may fail or find an ambiguous predecessor. The separate
-- check 'preceding' is what prevents a jump over the producer.
def trail (b : Body) (pc : Nat) : List Label :=
  match before b pc with
  | none => []
  | some op =>
    if op.label.opcode == "dup" then
      match before b op.pc with
      | some older => [op.label,older.label]
      | none => []
    else [op.label]

def original : List Label → Option Label
  | [l] | [⟨"dup",_,[]⟩,l] => some l
  | _ => none

abbrev Location := Nat × Label

def assignment (b : Body) (allow : Label → Bool) (n : Nat) (op : Op) : Option Location := do
  let ls := trail b op.pc
  let src ← original ls
  guard (op.label = word "setlocal_WC_0" (n+3) op.label.event ∧
    preceding b allow ls op.pc)
  return (ls.foldl previous op.pc,src)

def reach (b : Body) (n pc : Nat) (exits : Op → Bool) :=
  region b (fun op => !unwritten n op.label || exits op) pc

def ending (b : Body) (n pc : Nat) (exits : Op → Bool) :=
  let marks := reach b n pc exits
  b.code.toList.filter fun op => incoming marks op && exits op

def assigned (a : Image) (i n pc : Nat) (allow : Label → Bool)
    (exits : Op → Bool := fun _ => false) :=
  let b := atIndex a i
  let marks := reach b n pc exits
  let stores := writes b n marks
  sealedAt b allow pc marks (fun op => !unwritten n op.label || exits op) &&
    directOnly a i && interior b marks &&
    !stores.isEmpty && stores.all fun op => (assignment b allow n op).isSome

-- Search hint only. No call, even a send named raise, is treated as a
-- control-flow exit unless the corresponding Throws proof is supplied.
def raiseHint (op : Op) : Bool :=
  match op.label.operands with
  | .call _ _ argc _ :: _ => decide (op.label = send "raise" argc 20)
  | _ => false

def strategy (a : Image) (i n pc : Nat) (allow : Label → Bool) : Option (Op → Bool) :=
  if assigned a i n pc allow then some (fun _ => false)
  else if assigned a i n pc allow raiseHint then some raiseHint
  else none

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i n pc : Nat} {s t : State H} {value : Value → Prop} {exits : Op → Bool}

theorem strategy_ok {allow : Label → Bool} (ok : strategy a i n pc allow = some exits) :
    assigned a i n pc allow exits := by
  unfold strategy at ok
  split at ok
  · cases ok
    assumption
  split at ok
  · cases ok
    assumption
  · contradiction

def Offers (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (value : Value → Prop) (src : Location) :=
  ∀ s, (fetch (atIndex a i) src.1).map Op.label = some src.2 → At a host initial i src.1 s →
    ∀ k t, (step a.pool (host.vm i) src.2 s).2 = .take k t →
      ∃ v rest, t.stack = v :: rest ∧ value v

def Throws (a : Image) (host : Host H) (initial : Process H) (i : Nat) (op : Op) :=
  ∀ s, At a host initial i op.pc s → ∃ e t,
    (step a.pool (host.vm i) op.label s).2 = .stop (.raised e t)

structure Stores (a : Image) (host : Host H) (initial : Process H) (i n pc : Nat)
    (exits : Op → Bool) (value : Value → Prop) : Prop where
  results : ∀ op ∈ writes (atIndex a i) n (reach (atIndex a i) n pc exits), ∀ src,
    assignment (atIndex a i) (host.router.allow a.pool i) n op = some src →
    Offers a host initial i value src
  throws : ∀ op ∈ ending (atIndex a i) n pc exits, Throws a host initial i op

theorem stored {p : Pool} {rt : Runtime H} {e k : Nat} {v : Value} {xs : List Value}
    (stack : s.stack = v :: xs)
    (go : (step p rt (word "setlocal_WC_0" (n+3) e) s).2 = .take k t) :
    t.stack = xs ∧ t.locals[n]? = some v := by
  simp [step,Flow.Machine.advance,word,localSlot,stack] at go
  split at go
  · contradiction
  split at go
  · contradiction
  rename_i old found
  obtain ⟨rfl,rfl⟩ := go
  simp [(Array.getElem?_eq_some_iff.mp found).choose]

private theorem offered {ls : List Label} {l : Label}
    (h : Past a host initial i ls pc s) (src : original ls = some l)
    (known : Offers a host initial i value (ls.foldl previous pc,l)) :
    ∃ v rest, s.stack = v :: rest ∧ value v := by
  unfold original at src
  split at src
  · cases src
    cases h with
    | step found reached go _ => exact known _ found reached _ _ go
  · cases src
    cases h with
    | step _ _ dup prev =>
      cases prev with
      | step found reached go _ =>
        obtain ⟨v,rest,stack,fact⟩ := known _ found reached _ _ go
        simp [step,Flow.Machine.advance,stack] at dup
        obtain ⟨rfl,rfl⟩ := dup
        exact ⟨v,_,rfl,fact⟩
  · contradiction

theorem assignment_slot {op : Op} {loc : Location} {marks : Region}
    (init : Started a initial)
    (cert : assignment (atIndex a i) (host.router.allow a.pool i) n op = some loc)
    (known : Offers a host initial i value loc) : Boundary a host initial i n value marks op := by
  intro s seen k t move _
  simp [assignment,Option.bind_eq_some_iff,guard] at cert
  obtain ⟨l,src,⟨eq,check⟩,rfl⟩ := cert
  obtain ⟨v,rest,stack,fact⟩ := offered (past init seen check) src known
  rw [eq] at move
  exact ⟨v,(stored stack move).2,fact⟩

theorem assigned_slot (init : Started a initial) (seen : At a host initial i pc s)
    (cert : assigned a i n pc (host.router.allow a.pool i) exits)
    (privacy : Private a host i n) (known : Stores a host initial i n pc exits value) :
    Has value s n := by
  simp only [assigned,Bool.and_eq_true,List.all_eq_true] at cert
  apply through init seen cert.1.1.1.1 cert.1.1.1.2 privacy (no_entry cert.1.1.2)
  intro op mem flow
  by_cases write : unwritten n op.label
  · by_cases stop : exits op
    · rw [if_pos (by simp [stop])]
      intro u here k t go _
      obtain ⟨e,w,raised⟩ := known.throws op (List.mem_filter.mpr ⟨mem,by simp [flow,stop]⟩) u here
      rw [raised] at go
      contradiction
    · simp [write,stop]
  · rw [if_pos (by simp [write])]
    have member : op ∈ writes (atIndex a i) n (reach (atIndex a i) n pc exits) :=
      List.mem_filter.mpr ⟨mem,by simp [flow,write]⟩
    obtain ⟨src,found⟩ := Option.isSome_iff_exists.mp (cert.2 op member)
    exact assignment_slot init found (known.results op member src found)

end Site.Exec.Stack.Local
