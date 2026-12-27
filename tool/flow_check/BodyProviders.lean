import BodyContext
import BodyInitial
import BodyInputs
import BodyPacked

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
  | packed (q : Unpack.Packed) (r : Unpack.Field)
  deriving DecidableEq

def input (a : Image) (root i n pc : Nat) : Option Provider := do
  guard (root == i)
  return .argument n (← choice a i n pc (fun _ => true))

def unpack (a : Image) (root i : Nat) (r : Unpack.Field) : Provider :=
  match Unpack.packed a.pool (atIndex a i) r with
  | some q => .packed q r
  | none => .field root r

def source (a : Image) (root i pc : Nat) : Label → Option Provider
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => input a root i n pc
  | l => if external l then some (.operation l)
    else if let some v := constant a.pool l then some (.constant v)
    else (Unpack.select (atIndex a i) pc l).map (unpack a root i)

def Provides (a : Image) (host : Host H) (s : State H) (i : Nat) (property : Value → Prop) :
    Provider → Prop
  | .constant v => property v
  | .argument n _ => Argument a host s i property n
  | .operation l => Output a.pool (host.vm i) property l
  | .packed q r => q.Premise a.pool (host.vm i) property r
  | .field root r =>
    ∃ arrays, Unpack.Expands a.pool (host.vm i) arrays r.form ∧
      ∀ x, Started a (start root x s) →
        Unpack.Applies a host (start root x s) i property r arrays

def Provider.exact : Provider → Option Value
  | .constant v => some v
  | .packed q r => some (q.value r)
  | _ => none

theorem provides_exact {src : Provider} {v : Value} (given : Provides a host s i property src)
    (ok : src.exact = some v) : property v := by
  cases src <;> cases ok
  · exact given
  · exact given.1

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
      unfold unpack at data
      split at data
      · exact Unpack.offers checked init calls (Unpack.packed_value (by assumption) init calls data)
          u fetch seen k v go
      · obtain ⟨arrays,law,typed⟩ := data
        exact Unpack.offers checked init calls ⟨arrays,law,typed x init⟩ u fetch seen k v go

def Filter (property : Value → Prop) (filtered : Bool) (v : Value) :=
  if filtered then TrueValue v → property v else property v

end Site.Exec.Stack.Binding
