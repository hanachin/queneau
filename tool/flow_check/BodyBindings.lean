import BodyContext
import BodyInitial
import BodyInputs
import BodyDestructure

/-! Extract a list of input arguments, producers and non-returning
    operations for one local. The same proof works for e.g. strings
    and numbers. A read of a formal is checked against the entry state,
    never postulated true for every VM local. -/
namespace Site.Exec.Stack.Binding
open Flow Flow.Machine Origin Local

variable {H : Type} {a : Image} {host : Host H} {root i n x pc : Nat} {s t : State H}
  {property : Value → Prop}

def external (l : Label) : Bool :=
  ["send","getinstancevariable","getlocal_WC_1","getglobal","opt_getconstant_path"].contains l.opcode ||
    Facts.creates l

def Output (p : Pool) (vm : Runtime H) (property : Value → Prop) (l : Label) :=
  ∀ s k t, (step p vm l s).2 = .take k t → ∃ v rest, t.stack = v :: rest ∧ property v

def Argument (a : Image) (host : Host H) (s : State H) (i : Nat) (property : Value → Prop)
    (n : Nat) := Private a host i n ∧ Has property s n

theorem argument {arg : Nat} (ok : root = i)
    (cert : choice a i n pc (fun _ => true) = some arg)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Argument a host s i property n) : Has property t n := by
  subst root
  apply choose_value (arg := arg) _ init _ seen
  · rw [calls i]; exact cert
  · constructor
    · exact data.1
    · intro y u eq
      simp [start] at eq
      exact eq.2 ▸ data.2
    · intro j y u op q _ _ route
      simp [calls j] at route

def constant (p : Pool) : Label → Option Value
  | ⟨"putnil",_,[]⟩ => some .nil
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ => some (.integer 0)
  | ⟨"putobject_INT2FIX_1_",_,[]⟩ => some (.integer 1)
  | ⟨"putobject",_,[.word id]⟩ => literal p id
  | _ => none

theorem constant_step {p : Pool} {rt : Runtime H} {l : Label} {v : Value}
    (found : constant p l = some v) (u : State H) :
    (step p rt l u).2 = .take 0 {u with stack := v :: u.stack} := by
  unfold constant at found
  split at found
  · cases found; rfl
  · cases found; rfl
  · cases found; rfl
  · simp [step,Flow.Machine.advance,found]
  · contradiction

inductive Provider where
  | constant (v : Value)
  | argument (slot position : Nat)
  | operation (l : Label)
  | field (root : Nat) (r : Unpack.Field)
  deriving DecidableEq

def input (a : Image) (root i n pc : Nat) : Option Provider := do
  guard (root == i)
  return .argument n (← choice a i n pc (fun _ => true))

def source (a : Image) (root i pc : Nat) : Label → Option Provider
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => input a root i n pc
  | l => if external l then some (.operation l)
    else if let some v := constant a.pool l then some (.constant v)
    else (Unpack.select (atIndex a i) pc l).map (Provider.field root)

def Provides (a : Image) (host : Host H) (s : State H) (i : Nat) (property : Value → Prop) :
    Provider → Prop
  | .constant v => property v
  | .argument n _ => Argument a host s i property n
  | .operation l => Output a.pool (host.vm i) property l
  | .field root r =>
    ∃ arrays, Unpack.Expands a.pool (host.vm i) arrays r.form ∧
      ∀ x, Started a (start root x s) →
        Unpack.Applies a host (start root x s) i property r arrays

theorem provided {p : Provider} {l : Label} (cert : source a root i pc l = some p)
    (init : Started a (start root x s)) (calls : Scope.Opaque a host)
    (data : Provides a host s i property p) :
    Offers a host (start root x s) i property (pc,l) := by
  intro u fetch seen k v go
  unfold source at cert
  split at cert
  · simp [input,guard,Option.bind_eq_some_iff] at cert
    obtain ⟨eq,arg,look,rfl⟩ := cert
    obtain ⟨z,h,typed⟩ := argument (property := property) eq look init seen calls data
    simp [step,Flow.Machine.advance,localSlot,h] at go
    obtain ⟨rfl,rfl⟩ := go
    exact ⟨z,_,rfl,typed⟩
  · split at cert
    · cases cert; exact data _ _ _ go
    · split at cert
      · rename_i val found
        cases cert
        rw [constant_step found] at go
        cases go
        exact ⟨val,_,rfl,data⟩
      rename_i no
      obtain ⟨r,checked,rfl⟩ := Option.map_eq_some_iff.mp cert
      obtain ⟨arrays,law,typed⟩ := data
      exact Unpack.offers checked init calls ⟨arrays,law,typed x init⟩ u fetch seen k v go

def store (a : Image) (root i n : Nat) (op : Op) : Option (List (Nat × Provider)) := do
  let (pc,l) ← assignment (atIndex a i) (fun _ => true) n op
  return [(pc,← source a root i pc l)]

inductive Requirement where
  | argument (position : Nat)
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

def inspect (a : Image) (root i n pc : Nat) (filterFalse : Bool) : Option Requirement :=
  (simple a root i n pc filterFalse).orElse fun _ => joint a root i n pc filterFalse

def Filter (property : Value → Prop) (filtered : Bool) (v : Value) :=
  if filtered then TrueValue v → property v else property v

def Holds (a : Image) (host : Host H) (s : State H) (x i n : Nat) (property : Value → Prop) :
    Requirement → Prop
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

theorem resolved {r : Requirement} {allowFalse : Bool}
    (cert : inspect a root i n pc allowFalse = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s x i n property r) :
    Has property t n := by
  unfold inspect at cert
  cases e : simple a root i n pc allowFalse with
  | none => rw [e] at cert; exact from_joint cert init seen calls data
  | some z =>
    rw [e] at cert
    change some z = some r at cert
    cases cert
    exact from_simple e init seen calls data

end Site.Exec.Stack.Binding
