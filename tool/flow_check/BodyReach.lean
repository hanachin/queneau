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
  marks.contains (op.dest.getD (nextPC op)) ||
    ((op.label.opcode == "branchif" || op.label.opcode == "branchunless" ||
      op.label.opcode == "branchnil") && marks.contains (nextPC op))

-- Search stops at writes. One reverse pass normally suffices. Growth,
-- order, and fuel affect cost and completeness only.
def traceBack (b : Body) (n : Nat) : Nat → Region → Region
  | 0,marks => marks
  | fuel+1,marks =>
    let larger := b.code.foldr (fun op acc =>
      if incoming acc op && unwritten n op.label then acc.insert op.pc else acc) marks
    if larger.size == marks.size then marks else traceBack b n fuel larger

def slice (b : Body) (n pc : Nat) : Region :=
  traceBack b n b.code.size ((∅ : Region).insert pc)

def closed (b : Body) (allow : Label → Bool) (n pc : Nat) (marks : Region) : Bool :=
  marks.contains pc && (rows b).all (fun h => !marks.contains h.cont) &&
    b.code.toList.all fun op =>
      (allow op.label || !marks.contains (nextPC op)) &&
      (!incoming marks op || !unwritten n op.label || marks.contains op.pc)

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
  {b : Body} {allow : Label → Bool}

theorem incoming_of_step {p : Pool} {rt : Runtime H} {op : Op} {k : Nat} {t : State H}
    (go : (step p rt op.label s).2 = .take k t)
    (seen : marks.contains (if k == 0 then op.dest.getD (nextPC op) else nextPC op)) :
    incoming marks op := by
  rcases successor go with rfl | ⟨rfl,one | one | one⟩
  · exact Bool.or_eq_true_iff.mpr (.inl seen)
  all_goals simp [incoming,one,show marks.contains (nextPC op) = true from seen]

theorem no_resume {x : Nat} (cert : closed b allow n pc marks)
    (here : marks.contains x) : ¬resumeAt b allow x := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at cert
  simp only [resumeAt,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  rintro (⟨h,mem,rfl⟩ | ⟨op,mem,rfl,no⟩)
  · simpa [here] using cert.1.2 h mem
  · have fact := (cert.2 op mem).1
    simp at no
    simp [here,no] at fact

-- Proof obligation at each reaching definition, not at every read.
def Written (a : Image) (host : Host H) (initial : Process H) (i n : Nat)
    (domain : Nat → Prop) (op : Op) :=
  ∀ s, At a host initial i op.pc s → ∀ k t,
    (step a.pool (host.vm i) op.label s).2 = .take k t → Slot domain t n

-- Proof obligation at an entry in the slice. Destructuring for blocks
-- precedes direct entry. Calls use their bound argument slots.
structure Entry (a : Image) (host : Host H) (initial : Process H) (i n : Nat)
    (domain : Nat → Prop) (marks : Region) : Prop where
  root : ∀ x s, initial = start i x s → entry (atIndex a i) x →
    marks.contains x → Slot domain s n
  call : ∀ j pc s op q x, At a host initial j pc s → fetch (atIndex a j) pc = some op →
    ¬host.router.allow a.pool j op.label →
    prepare host.router a.pool (signatures a) j op.label s = some q → q.target = i →
    (entries (atIndex a q.target))[q.ordinal]? = some x → marks.contains x → Slot domain q.callee n

theorem region_slot (init : Started a initial) (seen : At a host initial i pc s)
    (cert : closed (atIndex a i) (host.router.allow a.pool i) n pc marks)
    (only : directOnly a i) (privacy : Private a host i n)
    (input : Entry a host initial i n domain marks)
    (known : ∀ op ∈ writes (atIndex a i) n marks, Written a host initial i n domain op) :
    Slot domain s n := by
  let P : Predicate H := fun j x t => j = i → marks.contains x → Slot domain t n
  have ok := cert
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at ok
  suffices rules : Rules a host initial P from invariant init rules seen rfl ok.1.1
  constructor
  · rintro _ x t start allowed rfl flag
    exact input.root x t start allowed flag
  · rintro _ _ _ resumed rfl hit
    exact (no_resume cert hit resumed).elim
  · intro j h mem ne _ target
    exact (no_handler only mem ne target).elim
  · intro j x t op q dest atX load route made incoming eq hit
    exact input.call j x t op q dest atX load route made eq incoming hit
  · rintro _ x t op k u atX found _ ih go rfl hit
    have flow := incoming_of_step go hit
    have pos : op.pc = x := by simpa using Array.find?_some found
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
    by_cases safe : unwritten n op.label
    · have src := (ok.2 op mem).2
      simp [flow,safe,pos] at src
      obtain ⟨v,read,num⟩ := ih rfl src
      have keep := step_keeps privacy op.label t safe
      rw [go] at keep
      exact ⟨v,Eq.trans keep read,num⟩
    · exact known op (List.mem_filter.mpr ⟨mem,by simp [flow,safe]⟩) t (pos.symm ▸ atX) k u go

theorem path_slot (cert : pathParameter a i n pc (host.router.allow a.pool i) = some arg)
    (init : Started a initial) (given : Supplied a host initial i n arg domain)
    (seen : At a host initial i pc s) : Slot domain s n := by
  simp [pathParameter,guard,Option.bind_eq_some_iff] at cert
  apply region_slot init seen cert.2.1 cert.2.2.1 given.privacy
  · constructor
    · exact fun x t start _ _ => given.initialSlot x t start
    · intro j x t op q dest atX load route made eq _ _
      obtain ⟨v,source,typed⟩ := given.passed j x t op q atX load route made eq
      have bound := (supplied_args made).2
      rw [eq] at bound
      exact ⟨v,(method_slot cert.1 bound).trans source,typed⟩
  · simp [cert.2.2.2]

theorem choice_slot (cert : choice a i n pc (host.router.allow a.pool i) = some arg)
    (init : Started a initial) (given : Supplied a host initial i n arg domain)
    (seen : At a host initial i pc s) : Slot domain s n := by
  cases h : parameter a i n with
  | some k =>
    simp [choice,h] at cert
    exact slot (cert ▸ h) init given seen
  | none => exact path_slot (by simpa [choice,h] using cert) init given seen

end Site.Exec.Stack.Local
