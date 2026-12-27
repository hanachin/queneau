import BodyExceptions

/-! A concrete effectful exception protocol. Two arities, a lookup,
    user code evaluating the message, initializer failure and normal
    delivery. Unsupported operations end in an invalid state. -/
namespace FactoryVM
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Exceptions

structure World where
  fail : String
  log : List String := []
  input : Bytes := []
  heap : Array Bytes := #[]
  initialized : List Value := []
  deriving DecidableEq

abbrev S := State World
abbrev Effect := Except (Result World) S
def cls := Value.ref 10
def instanceValue := Value.ref 11
def messageValue := Value.ref 12
def lookupFailure := Value.ref 13
def argumentFailure := Value.ref 14
def initializerFailure := Value.ref 15

def note (s : S) (what : String) : S := {s with world := {s.world with log := s.world.log ++ [what]}}

def construct (_ : Value) (values : List Value) (s : S) : Prepared World :=
  let t := note {s with world := {s.world with initialized := values}} s!"initialize({values.length})"
  if s.world.fail == "construct" then .failed initializerFailure t else .object instanceValue t

def deliverTo (v : Value) (s : S) := (v,s)

inductive Command where
  | lookup | message | new0 | new1 | raise1 | raise2 | unsupported
  deriving DecidableEq

def decode (p : Site.Pool) : Label → Command
  | ⟨"opt_getconstant_path",_,[.word _]⟩ => .lookup
  | ⟨"send",_,[.call 1 16 0 [],.word 0]⟩ => .new0
  | ⟨"send",_,[.call 1 16 1 [],.word 0]⟩ => .new1
  | ⟨"send",_,[.call 2 20 1 [],.word 0]⟩ => .raise1
  | ⟨"send",_,[.call 2 20 2 [],.word 0]⟩ => .raise2
  | ⟨"send",_,[.call (id+1) 28 0 [],.word 0]⟩ =>
    if sym p id == some "message" then .message else .unsupported
  | _ => .unsupported

def impact : Command → Nat × Nat
  | .lookup => (0,1)
  | .message | .new0 => (1,1)
  | .new1 | .raise1 => (2,1)
  | .raise2 => (3,1)
  | .unsupported => (0,0)

def run (op : Command) (s : S) : Effect :=
  match op,s.stack with
  | .lookup,_ =>
    let t := note s "lookup"
    if s.world.fail == "lookup" then .error (.raised lookupFailure t) else .ok (put t cls)
  | .message,_ :: rest =>
    let t := note {s with stack := rest} "message"
    if s.world.fail == "message" then .error (.raised argumentFailure t) else .ok (put t messageValue)
  | .new0,.ref 10 :: rest => build (construct cls [] {s with stack := rest})
  | .new1,v :: .ref 10 :: rest => build (construct cls [v] {s with stack := rest})
  | .raise1,.ref 10 :: rest => throwPrepared deliverTo (construct cls [] {s with stack := rest})
  | .raise2,v :: .ref 10 :: rest => throwPrepared deliverTo (construct cls [v] {s with stack := rest})
  | .raise1,.ref 11 :: rest => throwPrepared deliverTo (.object instanceValue {s with stack := rest})
  | _,_ => .error .invalid

def primitive (p : Site.Pool) (l : Label) (s : S) : Effect :=
  let op := decode p l
  if Operands.effect l == some (impact op) then run op s else .error .invalid

def vm : Runtime World := ⟨primitive,fun s => .ok s⟩

def host : Host World where
  vm := fun _ => vm
  reason := fun _ _ _ => .error
  payload := fun _ v _ => v
  pop := fun _ v s => .ok (.raised v s)
  capture := fun _ _ _ s => s.world
  restore := fun _ _ _ s t => (s.locals,t.world)

open Operands

theorem stack {op : Command} {s t : S} (go : run op s = .ok t) :
    Delta (impact op).1 (impact op).2 s t := by
  unfold run at go
  split at go
  all_goals first
    | contradiction
    | (by_cases h : (s.world.fail == "construct") = true <;>
       simp only [construct,h,if_true,build,throwPrepared] at go <;>
       first | contradiction | cases go)
    | (split at go <;> first | contradiction | cases go)
  all_goals
    simp [impact,Delta,put,note, *]
    exact ⟨[_],rfl,rfl⟩

theorem primitives (p : Site.Pool) : Primitives p vm := by
  intro l r w h s t go
  simp only [vm,primitive] at go
  split at go
  · rename_i same
    rw [beq_iff_eq.mp same] at h
    have eq := Option.some.inj h
    have result := stack go
    rwa [eq] at result
  · contradiction

theorem resolve {p : Site.Pool} {i e k : Nat} {s t : S} {v : Value}
    (go : (step p vm (word "opt_getconstant_path" i e) s).2 = .take k t)
    (stack : t.stack = v :: s.stack) : v = cls := by
  change applyEffect (run .lookup s) = _ at go
  simp only [run] at go
  split at go
  · contradiction
  · cases go
    exact (List.cons.inj stack).1.symm

theorem create (p : Site.Pool) (args : List Value) (s : S) (small : args.length ≤ 1) :
    vm.primitive p (send "new" args.length) (operands s cls args) = build (construct cls args s) := by
  rcases args with _ | ⟨v,_ | rest⟩
  · rfl
  · rfl
  · simp at small

theorem direct (p : Site.Pool) (args : List Value) (s : S) (small : args.length ≤ 1) :
    vm.primitive p (send "raise" (args.length+1) 20) (operands s cls args) =
      throwPrepared deliverTo (construct cls args s) := by
  rcases args with _ | ⟨v,_ | rest⟩
  · rfl
  · rfl
  · simp at small

def protocol (p : Site.Pool) : Protocol p vm where
  isClass v := v = cls
  isInstance v := v = instanceValue
  make := construct
  sendException := deliverTo
  create := by rintro _ args s rfl small _; exact create p args s small
  classRaise := by rintro _ args s rfl small _; exact direct p args s small
  created := by
    intro c args s v t _ _ _ h
    unfold construct at h
    split at h <;> cases h
    rfl
  instanceRaise := by rintro _ t rfl _; rfl

def registry (args : List String) (a : Image) (i : Nat) : Registry args a host i where
  primitives := primitives _
  protocol := protocol _
  resolves := by
    intro l name path _ s t k v go stack
    unfold pathName at path
    split at path
    · exact resolve go stack
    · contradiction

theorem keeps (n : Nat) (p : Site.Pool) (l : Label) (s : S) :
    Local.Keeps n s (applyEffect (primitive p l s)) := by
  simp only [primitive]
  split
  · unfold run
    split
    all_goals try dsimp only
    all_goals first
      | rfl
      | trivial
      | (split <;> rfl)
      | (simp only [construct] <;> split <;> rfl)
  · trivial

def laws := ["exception-construction","exception:Problem"]

theorem certified {left right : IBF.Input} {count : Nat}
    (ok : Site.Exec.verify 64 laws left right = .ok (some count)) :
    ∃ a b, Site.readFor laws left = .ok (some a) ∧ Site.readFor laws right = .ok (some b) ∧
      ∀ i, Exceptions.check laws a (plans 64 laws a b) i →
        ∀ (s : S), Agreement a b host (start i 0 s) (start i 0 s) := by
  obtain ⟨a,b,l,r,proof⟩ := Exceptions.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro i cert s
  exact proof host i 0 0 s (.inl ⟨rfl,rfl⟩)
    (.inr ⟨cert,fun _ => rfl,fun j _ _ => ⟨registry laws a j⟩⟩)

def name : Value → Option String
  | .ref 11 => some "Problem"
  | .ref 13 => some "NameError"
  | .ref 14 => some "ArgumentError"
  | .ref 15 => some "RuntimeError"
  | _ => none

def sample (a : Image) (i : Nat) (flag : Bool) (mode : String) : Option (List String) := do
  let initial : S := ⟨[],#[.bool flag],.ref 20,{fail := mode}⟩
  let ⟨_,[],⟨.done (.raised v s),_⟩⟩ := Stack.run a host 80 (start i 0 initial) | none
  return s.world.log ++ [← name v]

end FactoryVM
