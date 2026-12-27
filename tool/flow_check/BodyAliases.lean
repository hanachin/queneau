import BodyPrepared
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

-- Dynamic resolution can depend on receiver, execution context and
-- world. Only declared pairs have to share an address at each read.
structure Globals (args : List String) (p : Pool) (vm : Runtime H) where
  address : State H → IBF.Literal → Nat
  read : Nat → State H → Reply H
  shared : ∀ s, NamePairs.Respects (Site.Globals.pairs args) (address s)
  access : ∀ id name e s, p[id]? = some name →
    vm.primitive p (word "getglobal" id e) s = read (address s name) s

theorem global {args : List String} {q : Site.Globals.Read}
    (g : Globals args p vm) (ok : q.valid args p) (s : State H) (log : History) :
    Nonempty (AliasProtocol (scalar p vm) (.globalRead q) (.live s log)) := by
  obtain ⟨x,y,left,right,_,path⟩ := Site.Globals.path ok
  have eq := NamePairs.forced (g.shared s) (NamePairs.exact_iff.mpr path)
  refine ⟨⟨fun b => g.address s (if b then y else x),fun loc _ => finish log (g.read loc s),eq,?_⟩⟩
  intro b
  change finish log (vm.primitive p (word "getglobal" (q.index b) q.event) s) = _
  cases b
  · exact congrArg (finish log) (g.access q.first x q.event s left)
  · exact congrArg (finish log) (g.access q.second y q.event s right)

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

def find (a : Image) (root i pc : Nat) : Option Prepared.Receiver := do
  let r ← Prepared.find a root i pc 1
  guard (Operands.height r.earlier == some 1)
  return r

variable {a : Image} {root i pc x : Nat} {s t : State H} {host : Host H}

theorem keys {q : Prepared.Receiver} (ok : find a root i pc = some q)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host)
    (d : Dictionaries a.pool (host.vm i))
    (stack : Operands.Primitives a.pool (host.vm i))
    (input : q.source.Holds a host s x i d.eligible) (log : History) :
    Nonempty (AliasProtocol (scalar a.pool (host.vm i)) .hashKey (.live t log)) := by
  simp [find,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨found,count⟩ := ok
  obtain ⟨args,r,rest,len,shape,eligible⟩ :=
    Prepared.preserved (property := d.eligible) found init seen calls input stack count
  obtain ⟨key,rfl⟩ := List.length_eq_one_iff.mp len
  have same : t = put (put {t with stack := rest} r) key := by
    change t = {t with stack := key :: r :: rest}
    simp only [List.singleton_append] at shape
    rw [← shape]
  rw [same]
  exact lookup d _ _ _ eligible log

inductive Demand where
  | globals (q : Site.Globals.Read)
  | keys (q : Prepared.Receiver)
  | method (q : Methods.Call)
  deriving DecidableEq

def scheme : Context.Scheme Demand where
  inspect args a root i pc
    | .law _ (.aliasRead (.globalRead q) _) _ _ => if q.valid args a.pool then some (.globals q) else none
    | .law _ (.aliasRead .hashKey _) _ _ => (find a root i pc).map Demand.keys
    | .law _ (.aliasRead (.method q) _) _ _ => if q.valid args a.pool then some (.method q) else none
    | _ => none
  requires args a host s x i
    | .globals _ => Nonempty (Globals args a.pool (host.vm i))
    | .method _ => Nonempty (Method.Protocol args a.pool (host.vm i))
    | .keys q => ∃ d : Dictionaries a.pool (host.vm i), Operands.Primitives a.pool (host.vm i) ∧
        q.source.Holds a host s x i d.eligible
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · split at ok
      · rename_i valid
        cases ok
        obtain ⟨g⟩ := req
        exact global g valid t log
      · contradiction
    · obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨d,stack,typed⟩ := req
      exact keys found init seen calls d stack typed log
    · split at ok
      · rename_i valid
        cases ok
        obtain ⟨d⟩ := req
        exact Method.applicable d valid t log
      · contradiction
    · contradiction

end Site.Exec.Stack.Aliases
