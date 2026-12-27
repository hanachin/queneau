import BodyOperands
import BodyLaws

/-! From single-operation contracts for an exception class and its
    instances to a construction rule on the actual operand stack.
    The lookup contract is separate: an accepted spelling need not
    refer to its usual class. -/
namespace Site.Exec.Stack.Exceptions
open Flow Flow.Machine Origin Operands

variable {H : Type} {p : Pool} {vm : Runtime H}

-- Arguments are in VM stack order (zero or one for this rule). The
-- remaining frame starts with the receiver of the surrounding raise.
def operands (base : State H) (cls : Value) (args : List Value) :=
  {base with stack := args ++ cls :: base.stack}

def receiver (t : State H) := ∃ rest, t.stack = t.self :: rest

def build : Prepared H → Except (Result H) (State H)
  | .object v t => .ok (put t v)
  | .failed e t => .error (.raised e t)

def throwPrepared (sendException : Value → State H → Value × State H) :
    Prepared H → Except (Result H) (State H)
  | .object v t =>
    let result := sendException v t
    .error (.raised result.1 result.2)
  | .failed e t => .error (.raised e t)

-- Calling .exception on a class uses the same effectful construction
-- as .new. For instances made by it, .exception without arguments
-- returns the instance unchanged. Both operations can fail, and actual
-- delivery (which may itself replace the exception) is left open.
structure Protocol (p : Pool) (vm : Runtime H) where
  isClass : Value → Prop
  isInstance : Value → Prop
  make : Value → List Value → State H → Prepared H
  sendException : Value → State H → Value × State H
  create : ∀ cls args base, isClass cls → args.length ≤ 1 → receiver base →
    vm.primitive p (send "new" args.length) (operands base cls args) =
      build (make cls args base)
  classRaise : ∀ cls args base, isClass cls → args.length ≤ 1 → receiver base →
    vm.primitive p (send "raise" (args.length+1) 20) (operands base cls args) =
      throwPrepared sendException (make cls args base)
  created : ∀ cls args base v t, isClass cls → args.length ≤ 1 → receiver base →
    make cls args base = .object v t → isInstance v
  instanceRaise : ∀ v t, isInstance v → receiver t →
    vm.primitive p (send "raise" 1 20) (put t v) = throwPrepared sendException (.object v t)

variable {cls v : Value} {args : List Value} {base t : State H} {n : Nat}

private theorem keep_receiver (facts : Primitives p vm) (valid : receiver base)
    (success : vm.primitive p (send "new" args.length) (operands base cls args) = .ok (put t v)) :
    receiver t := by
  have impact : Operands.effect (send "new" args.length) = some (args.length+1,1) := by
    simp [Operands.effect,Site.effect,send,guard]
  obtain ⟨same,_,vs,count,stack⟩ := facts _ _ _ impact _ _ success
  obtain ⟨rest,h⟩ := valid
  change t.self = base.self at same
  change v :: t.stack = vs ++ (args ++ cls :: base.stack).drop (args.length+1) at stack
  have tail := congrArg (List.drop 1) stack
  rw [List.drop_left' count,List.drop_length_add_append] at tail
  exact ⟨rest,by simpa [same,h] using tail⟩

private theorem scalar_new {prep : Prepared H} {s : State H}
    (ok : vm.primitive p (send "new" n) s = build prep) (log : History) :
    scalar p vm (send "new" n) (.live s log) = materialize log prep := by
  have he : Flow.Machine.advance p vm (send "new" n) s = (false,applyEffect (build prep)) :=
    congrArg (fun e => (false,applyEffect e)) ok
  cases prep <;> simp [scalar,step,he,record,materialize,build,applyEffect]

private theorem scalar_raise {prep : Prepared H} {s : State H}
    {deliverTo : Value → State H → Value × State H}
    (ok : vm.primitive p (send "raise" n 20) s = throwPrepared deliverTo prep) (log : History) :
    scalar p vm (send "raise" n 20) (.live s log) = deliver log deliverTo prep := by
  have he : Flow.Machine.advance p vm (send "raise" n 20) s =
      (false,applyEffect (throwPrepared deliverTo prep)) :=
    congrArg (fun e => (false,applyEffect e)) ok
  cases prep <;> simp [scalar,step,he,record,deliver,throwPrepared,applyEffect]

theorem factory (facts : Primitives p vm) (protocol : Protocol p vm)
    (usual : protocol.isClass cls) (size : args.length ≤ 1) (valid : receiver base)
    (log : History) : Nonempty (Factory p vm args.length (operands base cls args) log) := by
  have create := protocol.create cls args base usual size valid
  refine ⟨⟨protocol.make cls args base,protocol.make cls args base,.object,
    protocol.sendException,?_,scalar_new create log,
    scalar_raise (protocol.classRaise cls args base usual size valid) log,rfl,
    fun _ _ _ => rfl,?_⟩⟩
  · obtain ⟨rest,h⟩ := valid
    simp [operands,h]
  · intro v t good
    have made := protocol.created cls args base v t usual size valid good
    rw [good] at create
    have saved := keep_receiver facts valid (v := v) (t := t) create
    exact scalar_raise (protocol.instanceRaise v t made saved) log

end Site.Exec.Stack.Exceptions
