import BodyExpression
import BodyStrings
import BodyReach

/-! A shared expression after a frozen literal. Its last instruction
    supplies the dynamic string. Keep evaluation errors, stack contents
    below the literal, and changes to locals and heap through the call. -/
namespace Site.Exec.Stack.Strings
open Flow Flow.Machine Operands

variable {H : Type} {p : Pool} {vm : Runtime H} {d : Text.Strings H}
  {l : Label} {xs : Array Label} {tail : Option Label} {s : State H}

inductive Source where
  | slot (n : Nat)
  | operation (l : Label)
  deriving DecidableEq

def identify : List Label → Option Source
  | [⟨"getlocal_WC_0",_,[.word (i+3)]⟩] => some (.slot i)
  | l :: _ =>
    if ["getlocal_WC_1","getinstancevariable","send"].contains l.opcode then some (.operation l)
    else none
  | _ => none

def inspect (p : Pool) (l : Label) (xs : Array Label) (tail : Option Label) : Option Source := do
  guard ((Text.constant p l).isSome && Text.End p tail)
  guard (height xs.toList.reverse == some 1)
  identify xs.toList.reverse

def Readable (d : Text.Strings H) (h : H) (v : Value) := (d.read h v).isSome = true

-- Bytes may vary across worlds. This condition promises continued
-- readability and encoding compatibility, not an immutable argument.
def Ordinary (d : Text.Strings H) (v : Value) := ∀ h, Readable d h v

def Supplies (d : Text.Strings H) (p : Pool) (vm : Runtime H) (s : State H) : Source → Prop
  | .slot n => Local.Has (Ordinary d) s n
  | .operation op => Produces p vm op (Readable d)

variable {src : Source}

private theorem returned {code : List Label} {t : State H} {v : Value} {rest : List Value}
    (producer : identify code = some src) (typed : Supplies d p vm s src)
    (done : Evaluation p vm s code t) (stack : t.stack = v :: rest) :
    Readable d t.world v := by
  unfold identify at producer
  split at producer
  · cases producer
    exact localValue (property := Ordinary d) done stack typed t.world
  · split at producer
    · cases producer
      exact operation (property := Readable d) done stack typed
    · contradiction
  · contradiction

structure Standard (d : Text.Strings H) (p : Pool) (vm : Runtime H) : Prop where
  strings : Text.Protocol d p vm
  constants : Text.Frozen d p
  stack : Primitives p vm

theorem established (rules : Standard d p vm) (finish : Text.Finish d tail)
    (cert : inspect p l xs tail = some src) (typed : Supplies d p vm s src) (log : History) :
    Text.lead p vm l xs tail (.live s log) := by
  simp [inspect,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨⟨valid,last⟩,size,producer⟩ := cert
  obtain ⟨⟨u,a⟩,found⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨syntaxOk,same,push⟩ := Text.push_literal found
  refine ⟨a,syntaxOk,?_⟩
  rw [same,Site.append]
  have literal : Site.run (scalar p vm) #[l] (.live s log) = .live (put s u) log := push vm s log
  rw [literal]
  cases out : Site.run (scalar p vm) xs (.live (put s u) log) with
  | stop e h => exact .inl ⟨e,h,rfl,rfl⟩
  | live t h =>
    obtain ⟨done,v,stack⟩ := Operands.result out rules.stack size
    have given : Supplies d p vm (put s u) src := by cases src <;> exact typed
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp (returned producer given done stack)
    let base := {t with stack := s.stack}
    have first : d.read base.world u = some a := rules.constants l u a found t.world
    have second : d.read base.world v = some b := read
    have eq : t = put (put base u) v := by
      change t.stack = v :: u :: s.stack at stack
      change t = {t with stack := v :: u :: s.stack}
      rw [← stack]
    have holds : Text.Holds d base h [a,b] (.live t h) :=
      ⟨[u,v],by simp [List.mapM_cons,first,second],congrArg (fun x => Batch.live x h) eq⟩
    refine .inr ⟨d,base,h,b,holds,holds,?_⟩
    rw [eq]
    cases tail <;> exact Text.completed rules.strings rules.constants last finish first second h

end Site.Exec.Stack.Strings
