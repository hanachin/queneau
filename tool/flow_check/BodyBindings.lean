import BodyContext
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

inductive Provider where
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
    else (Unpack.select (atIndex a i) pc l).map (Provider.field root)

def Provides (a : Image) (host : Host H) (s : State H) (i : Nat) (property : Value → Prop) :
    Provider → Prop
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
    · obtain ⟨r,checked,rfl⟩ := Option.map_eq_some_iff.mp cert
      obtain ⟨arrays,law,typed⟩ := data
      exact Unpack.offers checked init calls ⟨arrays,law,typed x init⟩ u fetch seen k v go

def store (a : Image) (root i n : Nat) (op : Op) : Option (List (Nat × Provider)) := do
  let (pc,l) ← assignment (atIndex a i) (fun _ => true) n op
  return [(pc,← source a root i pc l)]

inductive Requirement where
  | argument (position : Nat)
  | stored (filtered : Bool) (sources : List (Nat × Provider)) (stops : List Op)
  deriving DecidableEq

def inspect (a : Image) (root i n pc : Nat) (filterFalse : Bool) : Option Requirement := do
  if let some pos := choice a i n pc (fun _ => true) then
    guard (root == i)
    return .argument pos
  let exits ← strategy a i n pc (fun _ => true)
  let b := atIndex a i
  let stores ← Context.collect (store a root i n) (writes b n (reach b n pc exits))
  return .stored (filterFalse && guarded a i n pc (fun _ => true)) stores (ending b n pc exits)

def Filter (property : Value → Prop) (filtered : Bool) (v : Value) :=
  if filtered then TrueValue v → property v else property v

def Holds (a : Image) (host : Host H) (s : State H) (i n : Nat) (property : Value → Prop) :
    Requirement → Prop
  | .argument _ => Argument a host s i property n
  | .stored filtered providers exits =>
    Private a host i n ∧
    (∀ item ∈ providers, Provides a host s i (Filter property filtered) item.2) ∧
    (∀ op ∈ exits, ∀ u, ∃ e v, (step a.pool (host.vm i) op.label u).2 = .stop (.raised e v))

theorem resolved {r : Requirement} {allowFalse : Bool}
    (cert : inspect a root i n pc allowFalse = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Holds a host s i n property r) :
    Has property t n := by
  unfold inspect at cert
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
    obtain ⟨v,read,known⟩ := assigned_slot init seen (strategy_ok strategyOk) data.1 stores
    refine ⟨v,read,?_⟩
    unfold Filter at known
    split at known
    · rename_i yes
      have guardOk := (Bool.and_eq_true_iff.mp yes).2
      rw [← calls i] at guardOk
      obtain ⟨w,got,truth⟩ := true_slot init seen guardOk data.1
      rw [read] at got
      exact known ((Option.some.inj got).symm ▸ truth)
    · exact known

end Site.Exec.Stack.Binding
