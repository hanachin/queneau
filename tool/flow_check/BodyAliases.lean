import BodyFallback
import BodyMethods

/-! Aliases are assumptions on *dispatch*, not the spelling of an
    instruction. Global reads share a location. Key tests must resolve
    to one implementation for a receiver whose source was checked. -/
namespace Site.Exec.Stack.Aliases
open Flow Flow.Machine Origin
variable {H : Type} {p : Pool} {vm : Runtime H}

abbrev Reply (H : Type) := Except (Result H) (State H)

def finish (log : History) (r : Reply H) : Batch H :=
  match applyEffect r with
  | .take _ s => .live s log
  | .stop e => .stop e log

structure Globals (p : Pool) (vm : Runtime H) where
  address : H → Nat → Nat
  read : Nat → State H → Reply H
  shared : ∀ h, address h (atomId (symbol "$0")) = address h (atomId (symbol "$PROGRAM_NAME"))
  access : ∀ id e s, vm.primitive p (word "getglobal" id e) s = read (address s.world id) s

theorem global (g : Globals p vm) (s : State H) (e : Nat) (log : History) :
    Nonempty (AliasProtocol (scalar p vm) (.programName e) (.live s log)) := by
  let index := fun b : Bool => atomId (symbol (if b then "$PROGRAM_NAME" else "$0"))
  refine ⟨⟨fun b => g.address s.world (index b),fun loc _ => finish log (g.read loc s),
    g.shared s.world,?_⟩⟩
  intro b
  change finish log (vm.primitive p (word "getglobal" (index b) e) s) = _
  rw [g.access]

def id (b : Bool) := atomId (symbol (if b then "key?" else "has_key?"))

-- The target can depend on the heap and receiver. Invocation gets the
-- actual argument and its effects and exceptions remain observable.
structure Dictionaries (p : Pool) (vm : Runtime H) where
  eligible : Value → Prop
  resolve : H → Value → Nat → Nat
  call : Nat → Value → Value → State H → Reply H
  shared : ∀ h r, eligible r → resolve h r (id false) = resolve h r (id true)
  dispatch : ∀ s r k b, eligible r →
    vm.primitive p (Alias.hashKey.label b) (put (put s r) k) = call (resolve s.world r (id b)) r k s

theorem lookup (d : Dictionaries p vm) (s : State H) (r key : Value)
    (eligible : d.eligible r) (log : History) :
    Nonempty (AliasProtocol (scalar p vm) .hashKey (.live (put (put s r) key) log)) := by
  refine ⟨⟨fun b => d.resolve s.world r (id b),fun addr _ => finish log (d.call addr r key s),
    d.shared s.world r eligible,?_⟩⟩
  intro b
  change finish log (vm.primitive p (Alias.hashKey.label b) (put (put s r) key)) = _
  rw [d.dispatch _ _ _ _ eligible]

structure Receiver where
  pc : Nat
  slot : Nat
  source : Binding.Variable
  deriving DecidableEq

def find (a : Image) (root i pc : Nat) : Option Receiver := do
  let body := atIndex a i
  let some ⟨⟨"putobject",e,[.word key]⟩,_,_⟩ := Local.before body pc | none
  let near := previous pc (word "putobject" key e)
  let some ⟨⟨"getlocal_WC_0",event,[.word (n+3)]⟩,_,_⟩ := Local.before body near | none
  let read := word "getlocal_WC_0" (n+3) event
  guard (preceding body (fun _ => true) [word "putobject" key e,read] pc)
  let src ← Binding.variableAt a root i n (previous near read)
  return ⟨previous near read,n,src⟩

variable {a : Image} {root i pc x : Nat} {s t : State H} {host : Host H}

theorem keys {q : Receiver} (ok : find a root i pc = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host)
    (d : Dictionaries a.pool (host.vm i))
    (input : q.source.Holds a host s i q.slot d.eligible) (log : History) :
    Nonempty (AliasProtocol (scalar a.pool (host.vm i)) .hashKey (.live t log)) := by
  unfold find at ok
  dsimp only at ok
  split at ok
  · split at ok
    · simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨path,src,known,rfl⟩ := ok
      rw [← calls i] at path
      cases past init seen path with
      | step _ _ push earlier =>
        cases earlier with
        | step _ atRead read _ =>
          obtain ⟨v,h,eligible⟩ := Binding.variable_value (property := d.eligible) known init atRead calls input
          simp [step,Flow.Machine.advance,word,localSlot,h] at read
          obtain ⟨rfl,rfl⟩ := read
          simp only [step,Flow.Machine.advance,word] at push
          split at push
          · cases push
            exact lookup d _ _ _ eligible log
          · contradiction
    · contradiction
  · contradiction

inductive Demand where
  | globals
  | keys (q : Receiver)
  | method (q : Methods.Call)
  deriving DecidableEq

def scheme : Context.Scheme Demand where
  inspect args a root i pc
    | .law _ (.aliasRead (.programName _) _) _ _ => some .globals
    | .law _ (.aliasRead .hashKey _) _ _ => (find a root i pc).map Demand.keys
    | .law _ (.aliasRead (.method q) _) _ _ => if q.valid args a.pool then some (.method q) else none
    | _ => none
  requires args a host s i
    | .globals => Nonempty (Globals a.pool (host.vm i))
    | .method _ => Nonempty (Method.Protocol args a.pool (host.vm i))
    | .keys q => ∃ d : Dictionaries a.pool (host.vm i), q.source.Holds a host s i q.slot d.eligible
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · cases ok
      obtain ⟨g⟩ := req
      exact global g t _ log
    · obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨d,typed⟩ := req
      exact keys found init seen calls d typed log
    · split at ok
      · rename_i valid
        cases ok
        obtain ⟨d⟩ := req
        exact Method.applicable d valid t log
      · contradiction
    · contradiction

end Site.Exec.Stack.Aliases
