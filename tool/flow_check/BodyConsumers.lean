import BodyExpression
import BodyFallback

/-! A successful call can refine an argument even if the argument was
    produced by a rescue join. Require the submitted position to be an
    actual receiver/argument, on every incoming edge, with no write
    between the load and the later use. -/
namespace Site.Exec.Stack.Consumer
open Flow Flow.Machine Origin Local Operands

structure Input where
  pc : Nat
  call : Label
  depth : Nat
  deriving DecidableEq

-- Search for a read below other arguments of this send. The separate
-- check validates the entire suffix, stack height and exact slot.
def locate (b : Body) (n : Nat) : Nat → Nat → Option (List Label × Nat)
  | 0,_ => none
  | fuel+1,pc => do
    let op ← before b pc
    let l := op.label
    if l = word "getlocal_WC_0" (n+3) l.event then return ([],l.event)
    let (ls,e) ← locate b n fuel op.pc
    return (l :: ls,e)

def find (b : Body) (n : Nat) (op : Op) : Option Input := do
  let ⟨"send",_,[.call (_+1) flags arity [],.word 0]⟩ := op.label | none
  guard ([16,20,28].contains flags)
  let (afterLoad,e) ← locate b n (min b.code.size (arity+1)) op.pc
  let k ← height afterLoad
  guard (k ≤ arity ∧ unwritten n op.label ∧ afterLoad.all (unwritten n))
  guard (preceding b (fun _ => true) (afterLoad ++ [word "getlocal_WC_0" (n+3) e]) op.pc)
  return ⟨op.pc,op.label,k⟩

def reads (b : Body) (n : Nat) (op : Op) := (find b n op).isSome

def inspect (a : Image) (i n pc : Nat) : Option (List Input) := do
  let b := atIndex a i
  let stops := reads b n
  let marks := region b stops pc
  guard (directOnly a i && sealedAt b (fun _ => true) pc marks stops && interior b marks)
  let relevant := b.code.toList.filter (incoming marks)
  guard (relevant.all fun op => stops op || unwritten n op.label)
  let calls := relevant.filterMap (find b n)
  guard (!calls.isEmpty)
  return calls

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i n pc : Nat} {s t : State H} {property : Value → Prop}

-- This is an extra contract on the input side of a primitive. It is
-- *not* generally implied by knowing its return type or method name.
def Accepts (p : Pool) (vm : Runtime H) (property : Value → Prop) (src : Input) :=
  ∀ s k t, (step p vm src.call s).2 = .take k t →
    ∀ v, s.stack[src.depth]? = some v → property v

def Holds (a : Image) (host : Host H) (i n : Nat) (property : Value → Prop) (sources : List Input) :=
  Private a host i n ∧ Primitives a.pool (host.vm i) ∧
    ∀ src ∈ sources, Accepts a.pool (host.vm i) property src

theorem kept {ls : List Label} (privacy : Private a host i n)
    (done : Evaluation a.pool (host.vm i) s ls t) (safe : ls.all (unwritten n)) :
    t.locals[n]? = s.locals[n]? := by
  induction done with
  | empty => rfl
  | @next l more u _ _ before go ih =>
    simp only [List.all_cons,Bool.and_eq_true] at safe
    have proof := step_keeps privacy _ u safe.1
    rw [go] at proof
    exact Eq.trans proof (ih safe.2)

theorem admitted {op : Op} {src : Input} {marks : Region}
    (init : Started a initial) (calls : Scope.Opaque a host)
    (privacy : Private a host i n) (facts : Primitives a.pool (host.vm i))
    (found : find (atIndex a i) n op = some src) (known : Accepts a.pool (host.vm i) property src) :
    Boundary a host initial i n property marks op := by
  intro u seen k v go _
  unfold find at found
  split at found
  · simp [Option.bind_eq_some_iff,guard] at found
    obtain ⟨_,afterLoad,e,_,depth,size,⟨_,safe,unmodified⟩,prior,rfl⟩ := found
    rw [← calls i] at prior
    obtain ⟨base,older,trace⟩ := operand (past init seen prior)
    obtain ⟨vs,_,len,stack⟩ := trace.delta facts size
    have fixed := kept privacy trace (List.all_eq_true.mpr unmodified)
    have keep := step_keeps privacy op.label u safe
    rw [go] at keep
    cases older with
    | @step _ state _ _ _ _ _ _ load _ =>
      cases read : state.locals[n]? with
      | none => simp [step,Flow.Machine.advance,word,localSlot,read] at load
      | some z =>
        simp [step,Flow.Machine.advance,word,localSlot,read] at load
        obtain ⟨rfl,rfl⟩ := load
        refine ⟨z,Eq.trans keep (fixed.trans read),known u k v go z ?_⟩
        simp [stack,← len]
  · contradiction

theorem resolved {sources : List Input}
    (init : Started a initial) (seen : At a host initial i pc t) (calls : Scope.Opaque a host)
    (ok : inspect a i n pc = some sources) (data : Holds a host i n property sources) :
    Has property t n := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨only,safe,inner⟩,all,_,rfl⟩ := ok
  rw [← calls i] at safe
  apply through init seen safe only data.1 (no_entry inner)
  intro op mem edge
  split
  · rename_i hit
    obtain ⟨src,lookup⟩ := Option.isSome_iff_exists.mp hit
    exact admitted init calls data.1 data.2.1 lookup
      (data.2.2 _ (List.mem_filterMap.mpr ⟨op,List.mem_filter.mpr ⟨mem,edge⟩,lookup⟩))
  · rename_i no
    obtain ⟨j,limit,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    exact all j limit edge (by simpa using no)

end Site.Exec.Stack.Consumer
