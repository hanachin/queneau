import BodyAliases
import BodyReadContracts

/-! Lift method and global protocols to arbitrary frame stacks.
    The executable verifier checks each use of an enabled operator.
    A successful return narrows the input only at its actual send.
    Uniform sites need no proposition about individual visits. -/
namespace Site.Exec

open Flow Flow.Machine

variable {H : Type} {p : Pool} {vm : Runtime H} {m : Nat} {args : List String}
  {a b : Body} {plan : Plan} {t : Point}

theorem Pair.permits (pair : Pair m args p a b plan) (mem : t ∈ plan) : Permitted m args p a t := by
  cases pair with
  | same => contradiction
  | changed v => exact v.permissions t mem

namespace Pred
open Predicate

-- One implementation of all five operations. All other calls, including
-- equality with a non-nil right operand, go to the supplied runtime.
private def binaryOp (vm : Runtime H) (p : Pool) (l : Label) (u : Unary) (s : State H) :=
  match s.stack with
  | .nil :: rest => reply u {s with stack := rest}
  | _ => vm.primitive p l s

def ordinary (vm : Runtime H) : Runtime H := {vm with
  primitive := fun p l s =>
    if l = Unary.negate.call then reply .negate s else
    if l = Unary.nilTest.call then reply .nilTest s else
    if l = Unary.eqNil.call then binaryOp vm p l .eqNil s else
    if l = Unary.neNil.call then binaryOp vm p l .neNil s else
    if l = Unary.caseNil.call then binaryOp vm p l .caseNil s else
    vm.primitive p l s }

theorem standard (p : Pool) (vm : Runtime H) (u : Unary) : Standard p (ordinary vm) u := by
  intro s
  cases u <;> rfl

def Operators (args : List String) (p : Pool) (vm : Runtime H) :=
  ∀ u : Unary, u.assumption ∈ args → Standard p vm u

def Returns (args : List String) (p : Pool) (vm : Runtime H) :=
  ∀ name given, (name,given) ∈ args.filterMap ReturnLaw.parse → ReturnLaw.Promised p vm name given

theorem required {c : Change} (ok : c.permitted m args p) (ops : Operators args p vm)
    (calls : Returns args p vm) : Requires p vm c := by
  simp only [Change.permitted,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  refine ⟨fun u hu => ops u (ok.2 u hu).1.2,?_⟩
  have auth := ok.1
  cases h : c.source with
  | any | literal => trivial
  | returned l name given =>
    rw [h] at auth
    simp only [Source.permitted,Bool.and_eq_true,decide_eq_true_eq] at auth
    exact fun s t => calls name given auth.1.2 l s t auth.2

end Pred
namespace Stack.Uniform

def guarded : Part → Bool
  | .guard .. => true
  | _ => false

def usesConversion : Part → Bool
  | .skip c .. => c.conversion
  | t => guarded t

def globalRead : Part → Bool
  | .law _ (.aliasRead (.globalRead _) _) _ _ => true
  | _ => false

def methodCall : Part → Bool
  | .law _ (.aliasRead (.method _) _) _ _ => true
  | _ => false

def supports (args : List String) (p : Pool) : Part → Bool
  | .pick .. | .decision .. | .hoist .. => false
  | .read c .. => (Replay.contextSlot c).isNone
  | .identity c .. => c.info.signature.isNone
  | .guard _ g h _ _ => (Guard.proveGraphs args p g h).isSome
  | .law x q i j => globalRead (.law x q i j) || methodCall (.law x q i j)
  | _ => true

-- Calls may enter another checked frame anywhere outside the
-- primitive intervals. This is a static constraint on the router.
structure Protocol (args : List String) (p : Pool) (a : Body) (vm : Runtime H)
    (allow : Label → Bool) (w : Plan) : Prop where
  reads : w.any (fun t => match t.part with | .read .. => true | _ => false) →
    Replay.Declarations args p a vm
  identities : w.any (fun q => match q.part with | .identity .. => true | _ => false) →
    Nonempty (SameValue.Protocol args p vm)
  operators : Pred.Operators args p vm
  returns : Pred.Returns args p vm
  globals : w.any (fun q => globalRead q.part) → Nonempty (Aliases.Globals args p vm)
  methods : w.any (fun q => methodCall q.part) → Nonempty (Method.Protocol args p vm)
  allocations : w.any (fun q => guarded q.part) → Facts.Allocations p vm
  conversion : w.any (fun q => usesConversion q.part) → "string-conversion" ∈ args →
    StringConversion.Returns p vm ∧ ∃ exact, StringConversion.Identity p vm exact
  primitives : w.all fun q => localOnly allow q.part

private theorem guardNeed {g h : Graph} {s : State H} (ok : (Guard.proveGraphs args p g h).isSome)
    (alloc : Facts.Allocations p vm) (calls : Pred.Returns args p vm)
    (conv : "string-conversion" ∈ args →
      StringConversion.Returns p vm ∧ ∃ exact, StringConversion.Identity p vm exact) :
    Region.pre args p vm g h s := by
  obtain ⟨⟨k,need,evidence⟩,found⟩ := Option.isSome_iff_exists.mp ok
  simp only [Region.pre,found]
  cases need with
  | none => exact (conv evidence.2.1).2
  | some c =>
    exact ⟨alloc, Guard.requires evidence.2.2.1 ⟨fun h => (conv h).1,calls⟩ g s⟩

variable {allow : Label → Bool}

theorem point (pair : Pair m args p a b plan) (rules : Protocol args p a vm allow plan)
    (mem : t ∈ plan) (uniform : supports args p t.part) (s : State H) (log : History) :
    Need args p vm s log t.part := by
  have permission := pair.permits mem
  obtain ⟨x,y,part⟩ := t
  cases part with
  | same | endPC | terminal => trivial
  | pick | decision | hoist => contradiction
  | identity => exact SameValue.basic uniform (rules.identities (List.any_eq_true.mpr ⟨_,mem,rfl⟩))
  | skip c _ _ =>
    have auth : c.permitted m args p := permission
    simp only [Fallthrough.Change.permitted,Bool.and_eq_true,decide_eq_true_eq] at auth
    have source := auth.1.1.1.1.2
    split at source
    · rename_i usingConv
      have selected : plan.any (fun q => usesConversion q.part) := List.any_eq_true.mpr ⟨_,mem,usingConv⟩
      obtain ⟨on,call⟩ := Bool.and_eq_true_iff.mp source
      have law := (rules.conversion selected (List.contains_iff_mem.mp on)).1
      intro u v step
      obtain ⟨id,tail,top⟩ := law.returns _ _ _ call step
      exact ⟨_,_,top,by cases c.given <;> simp [Contracts.Return.info,Facts.Info.ok]⟩
    · exact fun s t => rules.returns _ _ (of_decide_eq_true source) c.call s t auth.1.1.1.2
  | read c i j u v =>
    have ops : Pred.Rules p vm c.filters := by
      have ok : c.permitted m args p a := permission
      simp only [Reads.Change.permitted,Reads.Change.authorized,Bool.and_eq_true,List.all_eq_true,
        List.contains_iff_mem] at ok
      exact fun op h => rules.operators op (ok.1.1.2.2 op h).1.2
    refine ⟨Replay.declared permission (rules.reads (List.any_eq_true.mpr ⟨_,mem,rfl⟩)) ops,?_⟩
    have absent : Replay.contextSlot c = none := Option.isNone_iff_eq_none.mp uniform
    intro n someSlot
    rw [absent] at someSlot
    contradiction
  | observed c _ _ => exact Pred.required permission rules.operators rules.returns
  | guard =>
    have registered : plan.any (fun q => guarded q.part) := List.any_eq_true.mpr ⟨_,mem,rfl⟩
    have uses : plan.any (fun q => usesConversion q.part) := List.any_eq_true.mpr ⟨_,mem,rfl⟩
    exact guardNeed uniform (rules.allocations registered) rules.returns (rules.conversion uses)
  | law _ q _ _ =>
    cases q <;> try contradiction
    rename_i target _
    cases target with
    | hashKey => contradiction
    | method q =>
      obtain ⟨d⟩ := rules.methods (List.any_eq_true.mpr ⟨_,mem,rfl⟩)
      exact Method.applicable d (q := q) permission.2.1 s log
    | globalRead q =>
      obtain ⟨g⟩ := rules.globals (List.any_eq_true.mpr ⟨_,mem,rfl⟩)
      exact Aliases.global g (q := q) permission.2.1 s log

def covers (args : List String) (a : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun i => (maps i).all fun t => supports args a.pool t.part

def Holds (args : List String) (a : Image) (host : Host H) (maps : Maps) :=
  ∀ i, i < a.bodies.size → Protocol args a.pool (atIndex a i) (host.vm i) (host.router.allow a.pool i) (maps i)

-- For a mixed file, leave only the obligations that depend on the
-- incoming values. These can be handled by a separate invariant.
def Residual (args : List String) (a : Image) (maps : Maps) (host : Host H) (initial : Process H) :=
  ∀ n i rest pc s log, run a host n initial = ⟨i,rest,⟨.pc pc s,log⟩⟩ →
    ∀ t ∈ maps i, t.x = pc → ¬supports args a.pool t.part →
      Need args a.pool (host.vm i) s log t.part

variable {left right : Image} {host : Host H} {initial : Process H}

theorem bound (linked : LinkedImage m args left right (plans m args left right))
    {i : Nat} (mem : t ∈ plans m args left right i) : i < left.bodies.size := by
  apply Classical.byContradiction
  intro no
  have other : ¬i < right.bodies.size := linked.size ▸ no
  simp [plans,atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt no),
    Array.getElem?_eq_none (Nat.le_of_not_lt other),selected] at mem

theorem conditions (linked : LinkedImage m args left right (plans m args left right))
    (laws : Holds args left host (plans m args left right))
    (rest : Residual args left (plans m args left right) host initial) :
    Conditions args left (plans m args left right) host initial := by
  intro n i stack pc s log visit q mem eq
  have here := laws i (bound linked mem)
  refine ⟨?_,List.all_eq_true.mp here.primitives _ mem⟩
  by_cases h : supports args left.pool q.part
  · exact point (linked.bodies i) here mem h s log
  · exact rest n i stack pc s log visit q mem eq h

theorem complete (linked : LinkedImage m args left right (plans m args left right))
    (all : covers args left (plans m args left right))
    (laws : Holds args left host (plans m args left right)) :
    Conditions args left (plans m args left right) host initial := by
  apply conditions linked laws
  intro _ i _ _ _ _ _ t mem _ no
  exact False.elim (no (List.all_eq_true.mp (List.all_eq_true.mp all i
    (List.mem_range.mpr (bound linked mem))) t mem))

-- In a covered file every initial state is admissible. The protocol
-- covers the common runtime even if the first entry is a handler, or
-- uses a nonzero optional-argument offset, or calls itself forever.
theorem binary {x y : IBF.Input} {count : Nat} (ok : verify m args x y = .ok (some count)) :
    ∃ a b, Site.readPair args x y = .ok (some (a,b)) ∧
      LinkedImage m args a b (plans m args a b) ∧
      (covers args a (plans m args a b) →
      ∀ {H : Type} (host : Host H), Holds args a host (plans m args a b) →
        ∀ i pc pc' (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b host (start i pc s) (start i pc' s)) := by
  obtain ⟨a,b,l,linked,result⟩ := Stack.binary ok
  exact ⟨a,b,l,linked,fun all _ host laws i pc pc' s entry =>
    result host i pc pc' s entry (complete linked all laws)⟩

end Stack.Uniform
end Site.Exec
