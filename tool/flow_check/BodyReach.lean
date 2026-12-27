import BodyParameters

/-! A backward slice for one read of a local. Only the checker is
    trusted. In particular, under-approximating a loop cannot discharge
    an obligation. A resumed caller or handler continuation inside a
    slice currently requires the more conservative frame analysis. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

abbrev Region := Std.HashSet Nat

-- Destination zero is the only possible edge for an unconditional jump.
-- Include both edges even if a conditional is statically predictable.
def incoming (marks : Region) (op : Op) : Bool :=
  !(op.label.opcode == "leave" && op.label.operands.isEmpty) &&
  (marks.contains (op.dest.getD (nextPC op)) ||
    ((op.label.opcode == "branchif" || op.label.opcode == "branchunless" ||
      op.label.opcode == "branchnil") && marks.contains (nextPC op)))

-- Search stops at a definition or a guard. One reverse pass normally suffices. Growth,
-- order, and fuel affect cost and completeness only.
def traceBack (b : Body) (cut : Op → Bool) : Nat → Region → Region
  | 0,marks => marks
  | fuel+1,marks =>
    let larger := b.code.foldr (fun op acc =>
      if incoming acc op && !cut op then acc.insert op.pc else acc) marks
    if larger.size == marks.size then marks else traceBack b cut fuel larger

def region (b : Body) (cut : Op → Bool) (pc : Nat) : Region :=
  traceBack b cut b.code.size ((∅ : Region).insert pc)

def sealedAt (b : Body) (allow : Label → Bool) (pc : Nat) (marks : Region)
    (cut : Op → Bool) : Bool :=
  marks.contains pc && (rows b).all (fun h => !marks.contains h.cont) &&
    b.code.toList.all fun op =>
      (allow op.label || !marks.contains (nextPC op)) &&
      (!incoming marks op || cut op || marks.contains op.pc)

def slice (b : Body) (n pc : Nat) : Region :=
  region b (fun op => !unwritten n op.label) pc

def closed (b : Body) (allow : Label → Bool) (n pc : Nat) (marks : Region) : Bool :=
  sealedAt b allow pc marks fun op => !unwritten n op.label

def writes (b : Body) (n : Nat) (marks : Region) :=
  b.code.toList.filter fun op => incoming marks op && !unwritten n op.label

def pathParameter (a : Image) (i n pc : Nat) (allow : Label → Bool) : Option Nat := do
  let b := atIndex a i
  let k ← ordinal (signature b) n
  let marks := slice b n pc
  guard (closed b allow n pc marks && directOnly a i && (writes b n marks).isEmpty)
  return k

-- Prefer the result valid at every PC, including calls and rescues.
def choice (a : Image) (i n pc : Nat) (allow : Label → Bool) : Option Nat :=
  (parameter a i n).orElse fun _ => pathParameter a i n pc allow

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i n arg pc : Nat} {s : State H} {domain : Nat → Prop} {marks : Region}
  {b : Body} {allow : Label → Bool} {cut : Op → Bool}

private theorem live {p : Pool} {rt : Runtime H} {l : Label} {k : Nat} {t : State H}
    (go : (step p rt l s).2 = .take k t) :
    !(l.opcode == "leave" && l.operands.isEmpty) := by
  obtain ⟨name,e,operands⟩ := l
  simp
  by_cases eq : name = "leave"
  · subst name
    right
    intro h
    subst operands
    simp only [step,Flow.Machine.advance] at go
    split at go <;> contradiction
  · exact .inl eq

theorem incoming_of_step {p : Pool} {rt : Runtime H} {op : Op} {k : Nat} {t : State H}
    (go : (step p rt op.label s).2 = .take k t)
    (seen : marks.contains (if k == 0 then op.dest.getD (nextPC op) else nextPC op)) :
    incoming marks op := by
  refine Bool.and_eq_true_iff.mpr ⟨live go,?_⟩
  rcases successor go with rfl | ⟨rfl,one | one | one⟩
  · exact Bool.or_eq_true_iff.mpr (.inl seen)
  all_goals simp [one,show marks.contains (nextPC op) = true from seen]

theorem no_resume {x : Nat} (cert : sealedAt b allow pc marks cut)
    (here : marks.contains x) : ¬resumeAt b allow x := by
  simp only [sealedAt,Bool.and_eq_true,List.all_eq_true] at cert
  simp only [resumeAt,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  rintro (⟨h,mem,rfl⟩ | ⟨op,mem,rfl,no⟩)
  · simpa [here] using cert.1.2 h mem
  · have fact := (cert.2 op mem).1
    simp at no
    simp [here,no] at fact

-- Evidence at a cut may depend on the chosen edge.
def Boundary (a : Image) (host : Host H) (initial : Process H) (i n : Nat)
    (value : Value → Prop) (marks : Region) (op : Op) :=
  ∀ s, At a host initial i op.pc s → ∀ k t,
    (step a.pool (host.vm i) op.label s).2 = .take k t →
    marks.contains (if k == 0 then op.dest.getD (nextPC op) else nextPC op) → Has value t n

-- Proof obligation at an entry in the slice. Destructuring for blocks
-- precedes direct entry. Calls use their bound argument slots.
structure Entry (a : Image) (host : Host H) (initial : Process H) (i n : Nat)
    (value : Value → Prop) (marks : Region) : Prop where
  root : ∀ x s, initial = start i x s → entry (atIndex a i) x →
    marks.contains x → Has value s n
  call : ∀ j pc s op q x, At a host initial j pc s → fetch (atIndex a j) pc = some op →
    ¬host.router.allow a.pool j op.label →
    prepare host.router a.pool (signatures a) j op.label s = some q → q.target = i →
    (entries (atIndex a q.target))[q.ordinal]? = some x → marks.contains x → Has value q.callee n

def interior (b : Body) (marks : Region) :=
  !marks.contains 0 && (entries b).all fun x => !marks.contains x

theorem no_entry {value : Value → Prop} (no : interior (atIndex a i) marks) :
    Entry a host initial i n value marks := by
  simp only [interior,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at no
  constructor
  · intro x s h ent marked
    simp only [entry,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ent
    rcases ent with rfl | member
    · simp [no.1] at marked
    · simp [no.2 x member] at marked
  · intro j x t op q dest atX load route made eq incoming hit
    subst i
    simp [no.2 dest (List.mem_of_getElem? incoming)] at hit

-- Generic all-path induction for a fact about a single local.
theorem through {value : Value → Prop} (init : Started a initial) (seen : At a host initial i pc s)
    (cert : sealedAt (atIndex a i) (host.router.allow a.pool i) pc marks cut)
    (only : directOnly a i) (privacy : Private a host i n)
    (input : Entry a host initial i n value marks)
    (known : ∀ op ∈ (atIndex a i).code.toList, incoming marks op →
      if cut op then Boundary a host initial i n value marks op else unwritten n op.label) :
    Has value s n := by
  let P : Predicate H := fun j x t => j = i → marks.contains x → Has value t n
  have ok := cert
  simp only [sealedAt,Bool.and_eq_true,List.all_eq_true] at ok
  suffices rules : Rules a host initial P from invariant init rules seen rfl ok.1.1
  constructor
  · rintro _ x t start allowed rfl flag
    exact input.root x t start allowed flag
  · rintro _ _ _ _ resumed rfl hit
    exact (no_resume cert hit resumed).elim
  · intro j h _ mem ne enters _ target
    exact (no_handler only mem ne enters target).elim
  · intro j x t op q dest _ atX load route made incoming eq hit
    exact input.call j x t op q dest atX load route made eq incoming hit
  · rintro _ x t op k u atX found _ ih go rfl hit
    have flow := incoming_of_step go hit
    have pos : op.pc = x := by simpa using Array.find?_some found
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
    have fact := known op mem flow
    split at fact
    · exact fact t (pos.symm ▸ atX) k u go hit
    · rename_i safe
      have src := (ok.2 op mem).2
      simp [flow,safe,pos] at src
      obtain ⟨v,read,num⟩ := ih rfl src
      have keep := step_keeps privacy op.label t fact
      rw [go] at keep
      exact ⟨v,Eq.trans keep read,num⟩

theorem region_slot {value : Value → Prop} (init : Started a initial) (seen : At a host initial i pc s)
    (cert : closed (atIndex a i) (host.router.allow a.pool i) n pc marks)
    (only : directOnly a i) (privacy : Private a host i n)
    (input : Entry a host initial i n value marks)
    (known : ∀ op ∈ writes (atIndex a i) n marks, Boundary a host initial i n value marks op) :
    Has value s n := by
  apply through init seen cert only privacy input
  intro op mem flow
  split
  · exact known op (List.mem_filter.mpr ⟨mem,Bool.and_eq_true_iff.mpr ⟨flow,by assumption⟩⟩)
  · simpa using (by assumption : ¬(!unwritten n op.label) = true)

variable {value : Value → Prop}

theorem path_slot (cert : pathParameter a i n pc (host.router.allow a.pool i) = some arg)
    (init : Started a initial) (given : Received a host initial i n arg value)
    (seen : At a host initial i pc s) : Has value s n := by
  simp [pathParameter,guard,Option.bind_eq_some_iff] at cert
  apply region_slot (value := value) init seen cert.2.1 cert.2.2.1 given.privacy
  · constructor
    · exact fun x t start _ _ => given.initialSlot x t start
    · intro j x t op q dest atX load route made eq _ _
      obtain ⟨v,source,typed⟩ := given.passed j x t op q atX load route made eq
      have bound := (supplied_args made).2
      rw [eq] at bound
      exact ⟨v,(method_slot cert.1 bound).trans source,typed⟩
  · simp [cert.2.2.2]

theorem choose_value (cert : choice a i n pc (host.router.allow a.pool i) = some arg)
    (init : Started a initial) (given : Received a host initial i n arg value)
    (seen : At a host initial i pc s) : Has value s n := by
  cases h : parameter a i n with
  | some k =>
    simp [choice,h] at cert
    exact slot (cert ▸ h) init given seen
  | none => exact path_slot (by simpa [choice,h] using cert) init given seen

theorem choice_slot (cert : choice a i n pc (host.router.allow a.pool i) = some arg)
    (init : Started a initial) (given : Supplied a host initial i n arg domain)
    (seen : At a host initial i pc s) : Slot domain s n :=
  choose_value cert init given seen

end Site.Exec.Stack.Local
