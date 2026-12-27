import BodyFactory
import BodyInputs
import BodyScope

/-! Move exception-construction obligations from a raw 'new' stack
    at every visit to a registry of classes and their operations.
    The value returned by this actual lookup must be a covered class.
    A name alone never supplies a class or its behavior. -/
namespace Site.Exec.Stack.Exceptions
open Flow Flow.Machine Origin Operands

structure Location where
  label : Label
  pc : Nat
  name : String
  argc : Nat
  deriving DecidableEq

def permitted (args : List String) (name : String) :=
  builtin name || args.contains ("exception:" ++ name)

def identify (args : List String) (p : Pool) (b : Body) (allow : Label → Bool)
    (pc : Nat) (load : Array Label) (argc : Nat) : Option Location := do
  let ⟨"putself",e,[]⟩ :: path :: msg := load.toList | none
  let name ← pathName p b path
  let labels := msg.reverse
  guard (permitted args name)
  guard (argc ≤ 1 ∧ Operands.effect path = some (0,1) ∧ height labels = some argc)
  guard (preceding b allow (labels ++ [path,plain "putself" e]) pc)
  return ⟨path,previous (labels.foldl previous pc) path,name,argc⟩

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {args : List String} {i pc n : Nat} {s : State H} {loc : Location} {load : Array Label}

-- A source fact independent of both the class's identity and behavior.
-- The class remains on the stack even if the evaluation of a message
-- mutates a constant, and the recorded position is the actual lookup.
def Provenance (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (s : State H) (loc : Location) :=
  ∃ before after k cls base values,
    (fetch (atIndex a i) loc.pc).map Op.label = some loc.label ∧
    At a host initial i loc.pc before ∧
    (step a.pool (host.vm i) loc.label before).2 = .take k after ∧
    after.stack = cls :: before.stack ∧
    s = operands base cls values ∧ receiver base ∧
    base.stack = before.stack ∧ values.length = loc.argc

theorem provenance (init : Started a initial) (seen : At a host initial i pc s)
    (facts : Primitives a.pool (host.vm i))
    (cert : identify args a.pool (atIndex a i) (host.router.allow a.pool i) pc load n = some loc) :
    pathName a.pool (atIndex a i) loc.label = some loc.name ∧ permitted args loc.name ∧
      loc.argc = n ∧ n ≤ 1 ∧ Provenance a host initial i s loc := by
  unfold identify at cert
  split at cert
  · rename_i e path msg found
    simp [guard,Option.bind_eq_some_iff] at cert
    obtain ⟨name,read,permit,⟨size,constant,shape⟩,linear,rfl⟩ := cert
    refine ⟨read,permit,rfl,size,?_⟩
    obtain ⟨output,values,prior,same,len,stack⟩ :=
      preserved (labels := msg.reverse) facts (past init seen linear) shape
    cases prior with
    | @step _ before _ _ k _ fetch atX got old =>
      obtain ⟨saved,_,result,num,tail⟩ := delta facts constant got
      obtain ⟨cls,rfl⟩ := List.length_eq_one_iff.mp num
      simp at tail
      refine ⟨before,output,k,cls,{s with stack := before.stack},values,
        by simpa using fetch,by simpa using atX,got,tail,?_,?_,rfl,len⟩
      · simp [operands,← tail,← stack]
      · cases old with
        | @step _ earlier _ _ _ _ _ _ pushed _ =>
          simp [step,Flow.Machine.advance,plain] at pushed
          obtain ⟨rfl,rfl⟩ := pushed
          exact ⟨earlier.stack,by simp [same,saved]⟩
  · contradiction

-- Contract on the host, independent of a run, safety category or Cop.
-- It allows lookup failure and changes of identity between visits.
structure Registry (args : List String) (a : Image) (host : Host H) (i : Nat) where
  primitives : Primitives a.pool (host.vm i)
  protocol : Protocol a.pool (host.vm i)
  resolves : ∀ l name, pathName a.pool (atIndex a i) l = some name → permitted args name →
    ∀ u v k cls, (step a.pool (host.vm i) l u).2 = .take k v →
      v.stack = cls :: u.stack → protocol.isClass cls

theorem established (init : Started a initial) (seen : At a host initial i pc s)
    (env : Registry args a host i)
    (cert : identify args a.pool (atIndex a i) (host.router.allow a.pool i) pc load n = some loc)
    (log : History) : Nonempty (Factory a.pool (host.vm i) n s log) := by
  obtain ⟨name,permit,arity,size,u,v,k,cls,base,values,_,_,got,stack,rfl,recv,_,len⟩ :=
    provenance init seen env.primitives cert
  have ordinary := env.resolves _ _ name permit u v k cls got stack
  have eq := len.trans arity
  rw [← eq] at size ⊢
  exact factory (args := values) env.primitives env.protocol ordinary size recv log

end Site.Exec.Stack.Exceptions
