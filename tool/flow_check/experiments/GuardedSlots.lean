import BodyTruth

/-! Keep two facts about a guarded local only on edges that can feed
    the read. A normal return may change the slot while preserving
    its required property. Traps do not return along these edges. -/
namespace GuardedNumbers.Slots
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin
open Site.Exec.Stack.Local

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i pc n k : Nat} {s t : State H} {op : Op} {domain : Nat → Prop}
  {value : Value → Prop} {marks : Region}

-- Allow only shapes whose actions are implemented in Machine.advance.
-- Everything else, including a taken branch, needs a host condition.
def internal (l : Label) : Bool :=
  match l.opcode,l.operands with
  | "putnil", [] | "putself", [] | "putobject_INT2FIX_0_", [] | "putobject_INT2FIX_1_", []
  | "putobject", [.word _] | "getlocal_WC_0", [.word _] | "setlocal_WC_0", [.word _]
  | "dup", [] | "pop", [] => true
  | _, _ => false

private theorem local_preserved (get : Bool) (idx : Nat)
    (safe : get = true ∨ idx ≠ n+3)
    (go : localSlot get idx s = .take k t) : t.locals[n]? = s.locals[n]? := by
  unfold localSlot at go
  split at go
  · contradiction
  rename_i valid
  split at go
  · contradiction
  split at go
  · cases go
    rfl
  rename_i no
  split at go
  · contradiction
  have ne : idx-3 ≠ n := by
    have := safe.resolve_left no
    omega
  cases go
  exact Array.getElem?_setIfInBounds_ne ne

private theorem internal_preserved {p : Machine.Pool} {vm : Runtime H} {l : Label}
    (plain : internal l) (ok : unwritten n l)
    (go : (step p vm l s).2 = .take k t) : t.locals[n]? = s.locals[n]? := by
  obtain ⟨name,event,xs⟩ := l
  simp only [internal] at plain
  split at plain <;> try contradiction
  all_goals subst_vars
  all_goals simp [step, Flow.Machine.advance] at go
  all_goals
    first
    | exact local_preserved true _ (.inl rfl) go
    | apply local_preserved false _ _ go; right; simpa [unwritten] using ok
    | obtain ⟨_,rfl⟩ := go; rfl
    | split at go <;> simp at go <;> obtain ⟨_,rfl⟩ := go <;> rfl

private theorem fallthrough {p : Machine.Pool} {vm : Runtime H} {l : Label}
    (go : (step p vm l s).2 = .take 1 t) : t.locals[n]? = s.locals[n]? := by
  obtain ⟨name,event,xs⟩ := l
  have kinds := (successor go).resolve_left (by decide)
  rcases kinds.2 with h | h | h <;> change name = _ at h <;> subst name
  all_goals
    cases xs <;> simp [step,Flow.Machine.advance,applyEffect] at go
    all_goals repeat' first | contradiction | subst t; rfl | split at go <;> try simp at go

-- Only the first successor can run a callback. A failed operation,
-- a handler transfer and a different successor owe no such answer.
def requests (b : Body) (n : Nat) (marks : Region) : List Op :=
  b.code.toList.filter fun op =>
    unwritten n op.label && !internal op.label && incoming marks op &&
      marks.contains (op.dest.getD (nextPC op))

def target (op : Op) (k : Nat) := if k == 0 then op.dest.getD (nextPC op) else nextPC op

-- A real continuation to this read, in the same activation and
-- without a new definition. A static edge alone is insufficient:
-- e.g. a later test of the fractional part may bypass the comparison.
inductive Leads (a : Image) (host : Host H) (i n pc : Nat) (marks : Region) :
    Nat → State H → Prop where
  | here {s} : Leads a host i n pc marks pc s
  | next {x u op k v} :
      fetch (atIndex a i) x = some op → host.router.allow a.pool i op.label →
      unwritten n op.label → (step a.pool (host.vm i) op.label u).2 = .take k v →
      marks.contains (target op k) → Leads a host i n pc marks (target op k) v →
      Leads a host i n pc marks x u

def Preserve (a : Image) (host : Host H) (initial : Process H)
    (i n pc : Nat) (value : Value → Prop) (marks : Region) : Prop :=
  ∀ op ∈ requests (atIndex a i) n marks,
  ∀ u, At a host initial i op.pc u → Has value u n → ∀ v,
    (step a.pool (host.vm i) op.label u).2 = .take 0 v →
      Leads a host i n pc marks (target op 0) v → Has value v n

theorem of_private (h : Local.Private a host i n) : Preserve a host initial i n pc value marks := by
  intro op mem u _ has v normal _
  simp only [requests,List.mem_filter,Bool.and_eq_true] at mem
  have ok := mem.2.1.1.1
  have same := step_keeps h op.label u ok
  rw [normal] at same
  obtain ⟨z,old,fact⟩ := has
  exact ⟨z,Eq.trans same old,fact⟩

theorem preserved (keep : Preserve a host initial i n pc value marks)
    (mem : op ∈ (atIndex a i).code.toList) (safe : unwritten n op.label)
    (atPC : At a host initial i op.pc s) (has : Has value s n)
    (go : (step a.pool (host.vm i) op.label s).2 = .take k t)
    (hit : marks.contains (target op k))
    (future : Leads a host i n pc marks (target op k) t) :
    Has value t n := by
  have equal (h : t.locals[n]? = s.locals[n]?) : Has value t n := by
    obtain ⟨z,read,v⟩ := has
    exact ⟨z,h.trans read,v⟩
  rcases successor go with rfl | ⟨rfl,_⟩
  · by_cases pure : internal op.label
    · exact equal (internal_preserved pure safe go)
    · apply keep op _ s atPC has t go future
      have edge := incoming_of_step go hit
      exact List.mem_filter.mpr ⟨mem,by simpa [safe,pure,edge,target] using hit⟩
  · exact equal (fallthrough go)

def Begin (a : Image) (host : Host H) (initial : Process H)
    (i n pc : Nat) (value : Value → Prop) (marks : Region) (op : Op) :=
  ∀ u, At a host initial i op.pc u → ∀ k v,
    (step a.pool (host.vm i) op.label u).2 = .take k v →
      marks.contains (target op k) → Leads a host i n pc marks (target op k) v → Has value v n

-- Propagate the required property on a path to the read. No entry
-- or resumption can bypass the cuts. Prefixes can have any length.
theorem through {cut : Op → Bool} (init : Started a initial) (seen : At a host initial i pc s)
    (sealed : sealedAt (atIndex a i) (host.router.allow a.pool i) pc marks cut)
    (only : directOnly a i) (no : interior (atIndex a i) marks)
    (keep : Preserve a host initial i n pc value marks)
    (known : ∀ op ∈ (atIndex a i).code.toList, incoming marks op →
      if cut op then Begin a host initial i n pc value marks op else unwritten n op.label) :
    Has value s n := by
  have ok := sealed
  simp only [sealedAt,Bool.and_eq_true,List.all_eq_true] at ok
  refine invariant (P := fun j x t => j = i → marks.contains x →
    Leads a host i n pc marks x t → Has value t n) init ?_ seen rfl ok.1.1 .here
  constructor
  · rintro _ x t start allowed rfl flag _
    exact (no_entry (host:=host) no).root x t start allowed flag
  · rintro _ _ _ _ resumed rfl hit
    exact (no_resume sealed hit resumed).elim
  · intro j h _ mem ne enters _ target
    exact (no_handler only mem ne enters target).elim
  · intro j x t op q dest _ atX load route made arg eq hit _
    exact (no_entry no).call j x t op q dest atX load route made eq arg hit
  · rintro _ x t op k u atX found allowed ih go rfl hit future
    have flow := incoming_of_step go hit
    have pos : op.pc = x := by simpa using Array.find?_some found
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
    have fact := known op mem flow
    split at fact
    · exact fact t (pos.symm ▸ atX) k u go hit future
    · rename_i safe
      have src := (ok.2 op mem).2
      simp [flow,safe,pos] at src
      have before := ih rfl src (.next found allowed fact go hit future)
      exact preserved keep mem fact (pos.symm ▸ atX) before go hit future

def data (b : Body) (n pc : Nat) := reach b n pc fun _ => false
def test (b : Body) (n pc : Nat) := region b (checkTest b (fun _ => true) n) pc

def Stable (a : Image) (host : Host H) (initial : Process H)
    (i n pc : Nat) (domain : Nat → Prop) : Prop :=
  Preserve a host initial i n pc (Local.Contract domain true) (data (atIndex a i) n pc) ∧
  Preserve a host initial i n pc TrueValue (test (atIndex a i) n pc)

theorem stable (h : Local.Private a host i n) : Stable a host initial i n pc domain :=
  ⟨of_private h,of_private h⟩

-- Replay exactly the suffix permitted by Local.assignment. A send may
-- be followed by dup (assignment used as a test) before setlocal.
def store? (a : Image) (host : Host H) (i : Nat) (op : Op) (ls : List Label)
    (u : State H) : Option (Nat × State H) := do
  let s ← match ls with
    | [_] => some u
    | [l,_] => match (step a.pool (host.vm i) l u).2 with
      | .take _ w => some w
      | _ => none
    | _ => none
  let .take k v := (step a.pool (host.vm i) op.label s).2 | none
  return (target op k,v)

def Feeds (a : Image) (host : Host H) (i n pc : Nat) (op : Op) (u : State H) :=
  ∃ x v, store? a host i op (trail (atIndex a i) op.pc) u = some (x,v) ∧
    (data (atIndex a i) n pc).contains x ∧ Leads a host i n pc (data (atIndex a i) n pc) x v

def Results (a : Image) (host : Host H) (initial : Process H)
    (i n pc : Nat) (value : Value → Prop) :=
  ∀ op ∈ writes (atIndex a i) n (data (atIndex a i) n pc), ∀ src,
    assignment (atIndex a i) (host.router.allow a.pool i) n op = some src →
    ∀ u, (fetch (atIndex a i) src.1).map Op.label = some src.2 →
    At a host initial i src.1 u → ∀ k t,
    (step a.pool (host.vm i) src.2 u).2 = .take k t → Feeds a host i n pc op t →
    ∃ z tail, t.stack = z :: tail ∧ value z

theorem results (old : Stores a host initial i n pc (fun _ => false) value) :
    Results a host initial i n pc value := by
  intro op mem src found u atPC visited k t go _
  exact old.results op mem src found u atPC visited k t go

private theorem from_send {l : Label}
    (init : Started a initial)
    (mem : op ∈ writes (atIndex a i) n (data (atIndex a i) n pc))
    (cert : assignment (atIndex a i) (host.router.allow a.pool i) n op = some (k,l))
    (known : Results a host initial i n pc value) :
    Begin a host initial i n pc value (data (atIndex a i) n pc) op := by
  intro u visit j v go hit future
  have proof := known op mem _ cert
  simp [assignment,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨source,orig,⟨eq,check⟩,rfl,rfl⟩ := cert
  have pastSteps := past init visit check
  have result : ∃ z tail, u.stack = z :: tail ∧ value z := by
    unfold original at orig
    split at orig
    · rename_i _ form
      cases orig
      rw [form] at pastSteps proof
      cases pastSteps with
      | step pos seen sent _ =>
        apply proof _ pos seen _ _ sent
        exact ⟨_,v,by simp [store?,form,go],hit,future⟩
    · rename_i _ _ form
      cases orig
      rw [form] at pastSteps proof
      cases pastSteps with
      | step _ _ dup prev =>
        cases prev with
        | step pos seen sent _ =>
          obtain ⟨z,rest,stack,cond⟩ := proof _ pos seen _ _ sent
            ⟨_,v,by simp [store?,form,dup,go],hit,future⟩
          simp [step,Flow.Machine.advance,stack] at dup
          obtain ⟨rfl,rfl⟩ := dup
          exact ⟨z,_,rfl,cond⟩
    · contradiction
  obtain ⟨z,tail,stack,valid⟩ := result
  rw [eq] at go
  exact ⟨z,(stored stack go).2,valid⟩

theorem assigned_value (init : Started a initial) (seen : At a host initial i pc s)
    (cert : assigned a i n pc (host.router.allow a.pool i))
    (keep : Preserve a host initial i n pc value (data (atIndex a i) n pc))
    (known : Results a host initial i n pc value) :
    Has value s n := by
  simp only [assigned,Bool.and_eq_true,List.all_eq_true] at cert
  apply through init seen cert.1.1.1.1 cert.1.1.1.2 cert.1.1.2 keep
  intro op mem flow
  by_cases safe : unwritten n op.label
  · simp [safe]
  · rw [if_pos (by simp [safe])]
    have member : op ∈ writes (atIndex a i) n (data (atIndex a i) n pc) :=
      List.mem_filter.mpr ⟨mem,by simp [data,flow,safe]⟩
    obtain ⟨src,found⟩ := Option.isSome_iff_exists.mp (cert.2 op member)
    obtain ⟨_,_⟩ := src
    exact from_send init member found known

private theorem tested_true {v : Value} {xs : List Value}
    (kind : op.label.opcode = "branchif" ∨ op.label.opcode = "branchunless")
    (empty : op.label.operands = []) (no : ¬marks.contains (falsePC op))
    (top : s.stack = v :: xs)
    (go : (step a.pool (host.vm i) op.label s).2 = .take k t)
    (hit : marks.contains (if k == 0 then op.dest.getD (nextPC op) else nextPC op)) :
    TrueValue v := by
  unfold TrueValue
  by_cases yes : v.truth
  · exact yes
  simp at yes
  rcases kind with eq | eq
  · simp [step,Flow.Machine.advance,eq,empty,top,branch,yes] at go
    simp [falsePC,eq] at no
    simp [← go.1,no] at hit
  · simp [step,Flow.Machine.advance,eq,empty,top,branch,yes,applyEffect] at go
    split at go
    · simp only [Action.take.injEq] at go
      simp [falsePC,eq] at no
      simp [← go.1,no] at hit
    · contradiction

theorem true_value (init : Started a initial) (seen : At a host initial i pc s)
    (cert : guarded a i n pc (host.router.allow a.pool i))
    (keep : Preserve a host initial i n pc TrueValue
      (region (atIndex a i) (checkTest (atIndex a i) (host.router.allow a.pool i) n) pc)) :
    Has TrueValue s n := by
  simp only [guarded,Bool.and_eq_true,List.all_eq_true] at cert
  apply through init seen cert.1.1.1 cert.1.1.2 cert.1.2 keep
  intro op mem flow
  have ok := cert.2 op mem
  simp only [flow,Bool.not_true,Bool.false_or] at ok
  split
  · rename_i cut
    rw [if_pos cut] at ok
    intro u atPC k v go hit future
    simp only [checkTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff] at cut
    obtain ⟨z,tail,top,read⟩ := same_slot (past init atPC cut.2) cut.1.2
    have safe : unwritten n op.label := by
      rcases cut.1.1.1 with eq | eq <;> simp [unwritten,eq]
    exact preserved keep mem safe atPC ⟨z,read,tested_true cut.1.1.1 cut.1.1.2
      (by intro bad; simp [bad] at ok) top go hit⟩ go hit future
  · rename_i no
    simpa [no] using ok

theorem numeric (init : Started a initial) (seen : At a host initial i pc s)
    (calls : host.router.allow a.pool i = (fun _ => true))
    (source : assigned a i n pc (fun _ => true))
    (truth : guarded a i n pc (fun _ => true))
    (stable : Stable a host initial i n pc domain)
    (known : Results a host initial i n pc (Contract domain true)) :
    Source.Slot domain s n := by
  rw [← calls] at source truth
  obtain ⟨z,read,cond⟩ := assigned_value init seen source stable.1 known
  obtain ⟨v,got,yes⟩ := true_value init seen truth (by rw [calls]; exact stable.2)
  rw [read] at got
  exact ⟨z,read,cond ((Option.some.inj got).symm ▸ yes)⟩

#print axioms internal_preserved
#print axioms fallthrough
#print axioms preserved
#print axioms through
#print axioms results
#print axioms from_send
#print axioms stable
#print axioms assigned_value
#print axioms true_value
#print axioms numeric

end GuardedNumbers.Slots
