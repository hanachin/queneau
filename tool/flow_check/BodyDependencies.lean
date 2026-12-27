import BodyRequirements

/-! Which parts of the initial state do the runtime contracts use?
    Composition takes a union of the participating local slots.
    The proof holds for arbitrary pairs of states with those slots
    in common. It does not identify executions on different inputs. -/
namespace Site.Exec.Stack.Context
open Flow Flow.Machine

variable {H α β : Type}

def Same (slots : List Nat) (s t : State H) :=
  ∀ n ∈ slots, s.locals[n]? = t.locals[n]?

structure Dependencies (f : Scheme α) where
  slots : α → List Nat
  transfer : ∀ {H : Type} {args a} {host : Host H} {s t : State H} {i r},
    Same (slots r) s t → f.requires args a host s i r → f.requires args a host t i r

namespace Dependencies

variable {s t : State H} {f : Scheme α} {g : Scheme β}

def orElse (p : Dependencies f) (q : Dependencies g) : Dependencies (f.orElse g) where
  slots := Sum.elim p.slots q.slots
  transfer := by
    intro H args a host s t i r same h
    cases r with
    | inl => exact p.transfer same h
    | inr => exact q.transfer same h

def distinct : List Nat → List Nat
  | [] => []
  | n :: ns =>
    let tail := distinct ns
    if n ∈ tail then tail else n :: tail

theorem mem_distinct (n : Nat) (ns : List Nat) : n ∈ distinct ns ↔ n ∈ ns := by
  induction ns with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct,List.mem_cons]
    split
    · rename_i seen
      rw [ih]
      exact ⟨Or.inr,fun h => h.elim (fun eq => ih.mp (eq.symm ▸ seen)) id⟩
    · simp [ih]

def inputs (p : Dependencies f) (cs : List (Claim α)) :=
  distinct (cs.flatMap fun c => p.slots c.demand)

theorem transfers (p : Dependencies f) {cs : List (Claim α)} {a : Image}
    {args : List String} {host : Host H} (agree : Same (p.inputs cs) s t)
    (facts : f.Holds args a host s cs) : f.Holds args a host t cs := by
  intro c mem
  apply p.transfer _ (facts c mem)
  intro n inList
  apply agree
  exact (mem_distinct _ _).mpr (List.mem_flatMap.mpr ⟨c,mem,inList⟩)

theorem iff (p : Dependencies f) {cs : List (Claim α)} {a : Image}
    {args : List String} {host : Host H} (agree : Same (p.inputs cs) s t) :
    f.Holds args a host s cs ↔ f.Holds args a host t cs :=
  ⟨p.transfers agree,p.transfers (fun n e => (agree n e).symm)⟩

def providers (sources : List (Nat × Binding.Provider)) : List Nat :=
  sources.filterMap fun item => match item.2 with
    | .argument n _ => some n
    | .operation _ => none

def binding (n : Nat) : Binding.Requirement → List Nat
  | .argument _ => [n]
  | .stored _ sources _ => providers sources

def variableSlots (n : Nat) : Binding.Variable → List Nat
  | .direct r => binding n r
  | .mixed r => n :: providers r.sources

def input : Input → List Nat
  | .slot n r => binding n r
  | .operation _ => []

def rangeInput : Ranges.Source → List Nat
  | .slot n r => variableSlots n r
  | _ => []

variable {a : Image} {host : Host H} {i n : Nat} {P : Value → Prop}

private theorem keep (same : s.locals[n]? = t.locals[n]?) (h : Local.Has P s n) :
    Local.Has P t n := by
  unfold Local.Has at *
  rwa [← same]

private theorem keepSources {sources : List (Nat × Binding.Provider)}
    (same : Same (providers sources) s t)
    (data : ∀ x ∈ sources, Binding.Provides a host s i P x.2) :
    ∀ x ∈ sources, Binding.Provides a host t i P x.2 := by
  rintro ⟨pc,source⟩ mem
  have fact := data _ mem
  cases source with
  | operation => exact fact
  | argument slot arg =>
    exact ⟨fact.1,keep (same slot (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)) fact.2⟩

private theorem keepBinding {r : Binding.Requirement} (same : Same (binding n r) s t)
    (fact : Binding.Holds a host s i n P r) : Binding.Holds a host t i n P r := by
  cases r with
  | argument => exact ⟨fact.1,keep (same n List.mem_cons_self) fact.2⟩
  | stored => exact ⟨fact.1,keepSources same fact.2.1,fact.2.2⟩

private theorem keepVariable {r : Binding.Variable} (same : Same (variableSlots n r) s t)
    (fact : Binding.Variable.Holds a host s i n P r) :
    Binding.Variable.Holds a host t i n P r := by
  cases r with
  | direct => exact keepBinding same fact
  | mixed =>
    exact ⟨fact.1,keep (same n List.mem_cons_self) fact.2.1,
      keepSources (fun j h => same j (List.mem_cons_of_mem _ h)) fact.2.2.1,fact.2.2.2⟩

private theorem keepRange {r : Ranges.Source} (same : Same (rangeInput r) s t)
    (fact : r.Holds a host s i P) : r.Holds a host t i P := by
  cases r with
  | slot => exact keepVariable same fact
  | _ => exact fact

def predicates : Dependencies Context.predicates := ⟨fun _ => [],fun _ h => h⟩
def guards : Dependencies Context.guards := ⟨fun _ => [],fun _ h => h⟩
def exceptions : Dependencies Context.exceptions := ⟨fun _ => [],fun _ h => h⟩

def numbers : Dependencies Context.numbers where
  slots d := input d.value
  transfer := by
    intro H args a host s t i d same h
    obtain ⟨domain,ops,typed⟩ := h
    refine ⟨domain,ops,?_⟩
    cases v : d.value <;> rw [v] at typed
    · exact keepBinding (by rw [v] at same; exact same) typed
    · exact typed

def strings : Dependencies Context.strings where
  slots d := input d.value
  transfer := by
    intro H args a host s t i d same h
    obtain ⟨data,ops,finish,typed,extra⟩ := h
    refine ⟨data,ops,finish,?_,extra⟩
    cases v : d.value <;> rw [v] at typed
    · exact keepBinding (by rw [v] at same; exact same) typed
    · exact typed

def ranges : Dependencies Ranges.scheme where
  slots d := rangeInput d.receiver ++ rangeInput d.start
  transfer := by
    intro H args a host s t i d same h
    obtain ⟨env,stack,recv,arg⟩ := h
    exact ⟨env,stack,keepRange (fun n m => same n (List.mem_append_left _ m)) recv,
      keepRange (fun n m => same n (List.mem_append_right _ m)) arg⟩

def aliases : Dependencies Aliases.scheme where
  slots
    | .globals | .method _ => []
    | .keys r => variableSlots r.slot r.source
  transfer := by
    intro H args a host s t i d same h
    cases d with
    | globals | method => exact h
    | keys r =>
      obtain ⟨dict,recv⟩ := h
      exact ⟨dict,keepVariable same recv⟩

def values : Dependencies Context.values := exceptions.orElse (strings.orElse (numbers.orElse guards))
def reads : Dependencies Context.reads where
  slots
    | .operation _ => []
    | .variable _ n f => variableSlots n f
  transfer := by
    intro H args a host s t i d same h
    cases d with
    | operation => exact h
    | «variable» => exact ⟨h.1,keepVariable same h.2⟩

def other : Dependencies Context.other := predicates.orElse (ranges.orElse (aliases.orElse values))

def skipped : Dependencies Context.skipped where
  slots _ := []
  transfer := by
    intro H args a host s t i d same h
    exact h

def identities : Dependencies Context.identities where
  slots _ := []
  transfer := by
    intro H args a host s t i d same h
    exact h

def all : Dependencies Context.all := identities.orElse (skipped.orElse (reads.orElse other))

end Dependencies
end Site.Exec.Stack.Context
