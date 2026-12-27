import BodyLineage

/-! Contracts of reads whose sources include assignments and method entries. -/
namespace Site.Exec.Stack.Binding
open Flow Flow.Machine Origin Local

variable {H : Type} {a : Image} {host : Host H} {root i n x pc : Nat} {s t : State H}
  {property : Value → Prop}

def store (a : Image) (root i n : Nat) (op : Op) : Option (List (Nat × Provider)) := do
  let (pc,l) ← assignment (atIndex a i) (fun _ => true) n op
  return [(pc,← source a root i pc l)]

inductive Requirement where
  | argument (position : Nat)
  | flow (conditions : List Lineage.Request)
  | joined (position : Nat) (fromEntry : List Nat) (filtered : Bool) (sources : List (Nat × Provider))
  | stored (filtered : Bool) (sources : List (Nat × Provider)) (stops : List Op)
  deriving DecidableEq

def simple (a : Image) (root i n pc : Nat) (filterFalse : Bool) : Option Requirement := do
  if let some pos := choice a i n pc (fun _ => true) then
    guard (root == i)
    return .argument pos
  let exits ← strategy a i n pc (fun _ => true)
  let b := atIndex a i
  let stores ← Context.collect (store a root i n) (writes b n (reach b n pc exits))
  return .stored (filterFalse && guarded a i n pc (fun _ => true)) stores (ending b n pc exits)

-- Stops at the last assignments to n. The entry slot is required
-- precisely at PCs from which the read could precede any such write.
def starts (b : Body) (marks : Region) :=
  (0 :: entries b).filter marks.contains

theorem contributes {b : Body} {marks : Region} {y : Nat} (valid : entry b y)
    (member : marks.contains y) : y ∈ starts b marks := by
  simp only [entry,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at valid
  exact List.mem_filter.mpr ⟨List.mem_cons.mpr valid,member⟩

def joint (a : Image) (root i n pc : Nat) (filterFalse : Bool) : Option Requirement := do
  let b := atIndex a i
  let k ← position (signature b) n
  let marks := slice b n pc
  guard (root == i && directOnly a i && Local.closed b (fun _ => true) n pc marks)
  let sources ← Context.collect (store a root i n) (writes b n marks)
  return .joined k (starts b marks) (filterFalse && guarded a i n pc (fun _ => true)) sources

def basic (a : Image) (root i n pc : Nat) (filterFalse : Bool) : Option Requirement :=
  (simple a root i n pc filterFalse).orElse fun _ => joint a root i n pc filterFalse

-- Use the smaller source list when possible. A per-edge truth test
-- can remove a literal definition before some, but not all,
-- stores. Only the more detailed analysis can justify that choice.
private def refineInputs : Option Requirement → Bool
  | none => true
  | some (.joined _ _ false sources) | some (.stored false sources _) =>
    sources.any fun r => match r.2 with
      | .constant _ => true
      | _ => false
  | _ => false

def inspect (a : Image) (root i n pc : Nat) (filterFalse : Bool) : Option Requirement :=
  let usual := basic a root i n pc filterFalse
  if refineInputs usual then
    match Lineage.inspect a root i n pc with
    | some rs =>
      if usual.isNone || rs.any (fun r => match r with
        | .output _ g (.constant v) => !g.includes v
        | _ => false) then some (.flow rs) else usual
    | none => usual
  else usual

def Holds (a : Image) (host : Host H) (s : State H) (x i n : Nat) (property : Value → Prop) :
    Requirement → Prop
  | .flow requests => Private a host i n ∧ Lineage.Requires a host s x i property requests
  | .argument _ => Argument a host s i property n
  | .joined _ pcs filtered providers =>
    Private a host i n ∧ (x ∈ pcs → Has (Filter property filtered) s n) ∧
    (∀ item ∈ providers, Provides a host s i (Filter property filtered) item.2)
  | .stored filtered providers exits =>
    Private a host i n ∧
    (∀ item ∈ providers, Provides a host s i (Filter property filtered) item.2) ∧
    (∀ op ∈ exits, ∀ u, ∃ e v, (step a.pool (host.vm i) op.label u).2 = .stop (.raised e v))

private theorem sharpen {allowFalse : Bool}
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (privacy : Private a host i n)
    (h : Has (Filter property (allowFalse && guarded a i n pc (fun _ => true))) t n) :
    Has property t n := by
  obtain ⟨v,read,known⟩ := h
  refine ⟨v,read,?_⟩
  unfold Filter at known
  split at known
  · rename_i yes
    have guardOk := (Bool.and_eq_true_iff.mp yes).2
    rw [← calls i] at guardOk
    obtain ⟨w,got,truth⟩ := true_slot init seen guardOk privacy
    rw [read] at got
    exact known ((Option.some.inj got).symm ▸ truth)
  · exact known

theorem from_joint {r : Requirement} {allowFalse : Bool}
    (cert : joint a root i n pc allowFalse = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s x i n property r) :
    Has property t n := by
  simp [joint,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨k,_,⟨rfl,only,safe⟩,sources,listed,rfl⟩ := cert
  obtain ⟨privacy,first,facts⟩ := data
  rw [← calls root] at safe
  apply sharpen (allowFalse := allowFalse) init seen calls privacy
  apply region_slot init seen safe only privacy
  · constructor
    · intro y u eq valid member
      simp [start] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact first (contributes valid member)
    · intro j y u op q dest _ _ route
      simp [calls j] at route
  · intro op mem
    obtain ⟨group,found,inside⟩ := Context.contained listed mem
    simp [store,Option.bind_eq_some_iff] at found
    obtain ⟨loc,l,assign,p,src,rfl⟩ := found
    rw [← calls root] at assign
    exact assignment_slot init assign (provided src init calls
        (facts _ (inside _ (List.mem_singleton_self _))))

theorem from_simple {r : Requirement} {allowFalse : Bool}
    (cert : simple a root i n pc allowFalse = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s x i n property r) :
    Has property t n := by
  unfold simple at cert
  split at cert
  · simp [guard,Option.bind_eq_some_iff] at cert
    obtain ⟨eq,rfl⟩ := cert
    exact argument eq (by assumption) init seen calls data
  · simp [Option.bind_eq_some_iff] at cert
    obtain ⟨exits,strategyOk,sources,listed,rfl⟩ := cert
    let filtered := allowFalse && guarded a i n pc (fun _ => true)
    have stores : Stores a host (start root x s) i n pc exits (Filter property filtered) := by
      constructor
      · intro op mem loc assign
        rw [calls i] at assign
        obtain ⟨group,found,inside⟩ := Context.contained listed mem
        simp [store,assign,Option.bind_eq_some_iff] at found
        obtain ⟨p,fromValue,rfl⟩ := found
        exact provided fromValue init calls (data.2.1 _ (inside _ (List.mem_singleton_self _)))
      · exact fun op mem u _ => data.2.2 op mem u
    rw [← calls i] at strategyOk
    exact sharpen init seen calls data.1 (assigned_slot init seen (strategy_ok strategyOk) data.1 stores)

theorem from_basic {r : Requirement} {allowFalse : Bool}
    (cert : basic a root i n pc allowFalse = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s x i n property r) :
    Has property t n := by
  unfold basic at cert
  cases e : simple a root i n pc allowFalse with
  | none => rw [e] at cert; exact from_joint cert init seen calls data
  | some z =>
    rw [e] at cert
    change some z = some r at cert
    cases cert
    exact from_simple e init seen calls data

theorem resolved {r : Requirement} {allowFalse : Bool}
    (cert : inspect a root i n pc allowFalse = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s x i n property r) :
    Has property t n := by
  simp only [inspect] at cert
  split at cert
  · split at cert
    · split at cert
      · cases cert
        exact Lineage.resolved (by assumption) init seen calls data.2
      · exact from_basic cert init seen calls data
    · exact from_basic cert init seen calls data
  · exact from_basic cert init seen calls data

end Site.Exec.Stack.Binding
