import BodyRequirements

/-! Project a set of contracts onto its input dependencies. Simple
    claims need only the listed local slots. A claim on a reached
    array may also depend on the world and route from the initial
    state. Never transfer it on the strength of equal references. -/
namespace Site.Exec.Stack.Context
open Flow Flow.Machine

variable {H α β : Type}

inductive Key where
  | slot (n : Nat)
  | initial
  deriving DecidableEq

def Key.matches (s t : State H) : Key → Prop
  | .slot n => s.locals[n]? = t.locals[n]?
  | .initial => s = t

def Same (keys : List Key) (s t : State H) :=
  ∀ k ∈ keys, k.matches s t

structure Dependencies (f : Scheme α) where
  slots : α → List Key
  transfer : ∀ {H : Type} {args a} {host : Host H} {s t : State H} {x i r},
    Same (slots r) s t → f.requires args a host s x i r → f.requires args a host t x i r

namespace Dependencies

variable {x : Nat} {s t : State H} {f : Scheme α} {g : Scheme β}

def orElse (p : Dependencies f) (q : Dependencies g) : Dependencies (f.orElse g) where
  slots := Sum.elim p.slots q.slots
  transfer := by
    intro H args a host s t x i r same h
    cases r with
    | inl => exact p.transfer same h
    | inr => exact q.transfer same h

def distinct : List Key → List Key
  | [] => []
  | n :: ns =>
    let tail := distinct ns
    if n ∈ tail then tail else n :: tail

theorem mem_distinct (n : Key) (ns : List Key) : n ∈ distinct ns ↔ n ∈ ns := by
  induction ns with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct,List.mem_cons]
    split
    · rename_i seen
      rw [ih]
      exact ⟨Or.inr,fun h => h.elim (fun eq => ih.mp (eq.symm ▸ seen)) id⟩
    · simp [ih]

def keys (p : Dependencies f) (cs : List (Claim α)) :=
  distinct (cs.flatMap fun c => p.slots c.demand)

def inputs (p : Dependencies f) (cs : List (Claim α)) :=
  (p.keys cs).filterMap fun
    | .slot n => some n
    | .initial => none

def contextual (p : Dependencies f) (cs : List (Claim α)) :=
  (p.keys cs).contains .initial

theorem slot_mem (p : Dependencies f) {cs : List (Claim α)} {n : Nat} :
    n ∈ p.inputs cs ↔ Key.slot n ∈ p.keys cs := by
  constructor
  · intro h
    obtain ⟨k,mem,sel⟩ := List.mem_filterMap.mp h
    cases k with
    | initial => contradiction
    | slot j => cases sel;exact mem
  · exact fun h => List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem transfers (p : Dependencies f) {cs : List (Claim α)} {a : Image}
    {args : List String} {host : Host H} (agree : Same (p.keys cs) s t)
    (facts : f.Holds args a host s x cs) : f.Holds args a host t x cs := by
  intro c mem
  apply p.transfer _ (facts c mem)
  intro n inList
  apply agree
  exact (mem_distinct _ _).mpr (List.mem_flatMap.mpr ⟨c,mem,inList⟩)

theorem iff (p : Dependencies f) {cs : List (Claim α)} {a : Image}
    {args : List String} {host : Host H} (agree : Same (p.keys cs) s t) :
    f.Holds args a host s x cs ↔ f.Holds args a host t x cs :=
  ⟨p.transfers agree,p.transfers (by intro k e; cases k <;> exact Eq.symm (agree _ e))⟩

def providers (sources : List (Nat × Binding.Provider)) : List Key :=
  sources.filterMap fun item => match item.2 with
    | .argument n _ => some (.slot n)
    | .constant _ | .operation _ | .packed .. => none
    | .field .. => some .initial

def request : Lineage.Request → List Key
  | .input _ n _ => [.slot n]
  | .output pc _ src => providers [(pc,src)]
  | _ => []

def binding (n : Nat) : Binding.Requirement → List Key
  | .argument _ => [.slot n]
  | .flow reqs => reqs.flatMap request
  | .joined _ _ _ sources => .slot n :: providers sources
  | .stored _ sources _ => providers sources

def variableSlots (n : Nat) : Binding.Variable → List Key
  | .direct r => binding n r
  | .mixed r => .slot n :: providers r.sources

def input : Input → List Key
  | .slot n r => binding n r
  | .operation _ => []

def preparedInput : Prepared.Source → List Key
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
  | constant | operation | packed => exact fact
  | field =>
    have eq : s = t := same .initial (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
    exact eq ▸ fact
  | argument slot arg =>
    exact ⟨fact.1,keep (same (.slot slot) (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)) fact.2⟩

private theorem keepRequests {rs : List Lineage.Request} (same : Same (rs.flatMap request) s t)
    (fact : Lineage.Requires a host s x i P rs) : Lineage.Requires a host t x i P rs := by
  intro r mem
  have here : Same (request r) s t :=
    fun j h => same j (List.mem_flatMap.mpr ⟨r,mem,h⟩)
  have h := fact _ mem
  cases r with
  | input _ j _ => exact fun hit => keep (here (.slot j) List.mem_cons_self) (h hit)
  | output pc g src =>
    have inS : ∀ v ∈ [(pc,src)], Binding.Provides a host s i (g.Only P) v.2 := by
      intro v present
      rw [List.mem_singleton.mp present]
      exact h
    exact keepSources here inS _ List.mem_cons_self
  | protect | poll | operands => exact h

private theorem keepBinding {r : Binding.Requirement} (same : Same (binding n r) s t)
    (fact : Binding.Holds a host s x i n P r) : Binding.Holds a host t x i n P r := by
  cases r with
  | argument => exact ⟨fact.1,keep (same (.slot n) List.mem_cons_self) fact.2⟩
  | flow => exact keepRequests same fact
  | joined =>
    exact ⟨fact.1,fun mem => keep (same (.slot n) List.mem_cons_self) (fact.2.1 mem),
      keepSources (fun j h => same j (List.mem_cons_of_mem _ h)) fact.2.2⟩
  | stored => exact ⟨fact.1,keepSources same fact.2.1,fact.2.2⟩

private theorem keepVariable {r : Binding.Variable} (same : Same (variableSlots n r) s t)
    (fact : Binding.Variable.Holds a host s x i n P r) :
    Binding.Variable.Holds a host t x i n P r := by
  cases r with
  | direct => exact keepBinding same fact
  | mixed =>
    exact ⟨fact.1,keep (same (.slot n) List.mem_cons_self) fact.2.1,
      keepSources (fun j h => same j (List.mem_cons_of_mem _ h)) fact.2.2.1,fact.2.2.2⟩

private theorem keepPrepared {r : Prepared.Source} (same : Same (preparedInput r) s t)
    (fact : r.Holds a host s x i P) : r.Holds a host t x i P := by
  cases r with
  | slot => exact keepVariable same fact
  | _ => exact fact

def predicates : Dependencies Context.predicates := ⟨fun _ => [],fun _ h => h⟩
def guards : Dependencies Context.guards := ⟨fun _ => [],fun _ h => h⟩
def exceptions : Dependencies Context.exceptions := ⟨fun _ => [],fun _ h => h⟩

def numbers : Dependencies Context.numbers where
  slots d := input d.value
  transfer := by
    intro H args a host s t x i d same h
    obtain ⟨domain,ops,typed⟩ := h
    refine ⟨domain,ops,?_⟩
    cases v : d.value <;> rw [v] at typed
    · exact keepBinding (by rw [v] at same; exact same) typed
    · exact typed

def strings : Dependencies Context.strings where
  slots d := input d.value
  transfer := by
    intro H args a host s t x i d same h
    obtain ⟨data,ops,finish,typed,extra⟩ := h
    refine ⟨data,ops,finish,?_,extra⟩
    cases v : d.value <;> rw [v] at typed
    · exact keepBinding (by rw [v] at same; exact same) typed
    · exact typed

def ranges : Dependencies Ranges.scheme where
  slots
    | .dynamic r arg => preparedInput r.source ++ preparedInput arg
    | .literal r _ => preparedInput r.source
  transfer := by
    intro H args a host s t x i d same h
    cases d with
    | dynamic r arg =>
      obtain ⟨env,stack,recv,start⟩ := h
      exact ⟨env,stack,keepPrepared (fun n m => same n (List.mem_append_left _ m)) recv,
        keepPrepared (fun n m => same n (List.mem_append_right _ m)) start⟩
    | literal r x =>
      obtain ⟨env,recv⟩ := h
      exact ⟨env,keepPrepared same recv⟩

def aliases : Dependencies Aliases.scheme where
  slots
    | .globals _ | .method _ => []
    | .keys r => preparedInput r.source
  transfer := by
    intro H args a host s t x i d same h
    cases d with
    | globals | method => exact h
    | keys r =>
      obtain ⟨dict,stack,recv⟩ := h
      exact ⟨dict,stack,keepPrepared same recv⟩

def values : Dependencies Context.values := exceptions.orElse (strings.orElse (numbers.orElse guards))
def suspended : Suspended → List Key
  | .present n => [.slot n]
  | .known n f => variableSlots n f

def reads : Dependencies Context.reads where
  slots
    | .again _ | .decision _ | .operation _ => []
    | .hoist _ rs => rs.flatMap suspended
    | .variable _ n f | .decisionSlot _ _ n f => variableSlots n f
  transfer := by
    intro H args a host s t x i d same h
    cases d with
    | again | decision | operation => exact h
    | hoist cut rs =>
      refine ⟨h.1,h.2.1,?_⟩
      intro item mem
      have eq : Same (suspended item) s t :=
        fun j m => same j (List.mem_flatMap.mpr ⟨item,mem,m⟩)
      have prior := h.2.2 item mem
      cases item with
      | known => exact keepVariable eq prior
      | present n =>
        have fixed : s.locals[n]? = t.locals[n]? := eq (.slot n) List.mem_cons_self
        exact ⟨prior.1,fixed ▸ prior.2⟩
    | «variable» | decisionSlot => exact ⟨h.1,keepVariable same h.2⟩

def other : Dependencies Context.other := predicates.orElse (ranges.orElse (aliases.orElse values))

def skipped : Dependencies Context.skipped where
  slots _ := []
  transfer := by
    intro H args a host s t x i d same h
    exact h

def identities : Dependencies Context.identities where
  slots _ := []
  transfer := by
    intro H args a host s t x i d same h
    exact h

def laterSlots : Option (Nat × Binding.Requirement) → List Key
  | none => []
  | some (n,r) => binding n r

def trailing : Dependencies Context.trailing where
  slots d := input d.value ++ laterSlots d.following
  transfer := by
    intro H args a host s t x i d same h
    obtain ⟨data,ops,stack,cp,typed,extra⟩ := h
    refine ⟨data,ops,stack,cp,?_,?_⟩
    · cases v : d.value <;> rw [v] at typed
      · rw [v] at same
        exact keepBinding (fun n m => same n (List.mem_append_left _ m)) typed
      · exact typed
    · cases v : d.following with
      | none => trivial
      | some pair =>
        obtain ⟨n,r⟩ := pair
        rw [v] at extra same
        exact ⟨extra.1,extra.2.1,keepBinding (fun n m => same n (List.mem_append_right _ m)) extra.2.2⟩

def integers : Dependencies Context.integers where
  slots claims := claims.flatMap fun d => input d.value
  transfer := by
    intro H args a host s t x i ds same h
    obtain ⟨size,ops,inputs⟩ := h
    refine ⟨size,ops,fun d mem => ?_⟩
    obtain ⟨stack,privacy,typed⟩ := inputs d mem
    have agree : Same (input d.value) s t :=
      fun n m => same n (List.mem_flatMap.mpr ⟨d,mem,m⟩)
    refine ⟨stack,privacy,?_⟩
    cases v : d.value <;> rw [v] at typed
    · exact keepBinding (by rw [v] at agree; exact agree) typed
    · exact typed

def offsets : Dependencies Indexing.scheme where
  slots r := match r.input with
    | .subject .. => [.initial]
    | .source data => preparedInput data
  transfer := by
    intro H args a host s t x i d same h
    obtain ⟨r,q⟩ := d
    obtain ⟨laws,env,typed⟩ := h
    refine ⟨laws,env,?_⟩
    cases r with
    | source => exact keepPrepared same typed
    | subject =>
      have eq : s = t := same .initial List.mem_cons_self
      subst t
      exact typed

def previous : Dependencies Context.previous :=
  offsets.orElse (integers.orElse (trailing.orElse (identities.orElse (skipped.orElse (reads.orElse other)))))

def interpolation : Dependencies Interpolation.scheme := ⟨fun _ => [],fun _ h => h⟩
def orderTests : Dependencies Context.orderTests := ⟨fun _ => [],fun _ h => h⟩
def all : Dependencies Context.all := orderTests.orElse (interpolation.orElse previous)

end Dependencies
end Site.Exec.Stack.Context
