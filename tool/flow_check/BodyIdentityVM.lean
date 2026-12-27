import BodyIdentity

/-! A concrete family of hosts for typed producers. The supplied
    effect can change any part of the machine or raise. A normal
    result carries its class after the effect. Identity dispatch
    does not invoke that effect. Other operations use the base VM. -/
namespace Site.Exec.SameValue.Model
open Flow Flow.Machine Site.Identity
variable {H : Type} {args : List String} {p : Pool} {l : Label} {k : String}
  {s t : State H} {n : Nat} {base : Runtime H}

structure Interface (H : Type) where
  heap : Heap H
  produce : (p : Pool) → Label → (k : String) → State H →
    Except (Result H) {t : State H // Top p heap k t}

def result (args : List String) (p : Pool) (l : Label) : Option String := do
  if let some k := Identity.creates p l then return k
  let name ← methodName p l
  let c ← (args.filterMap resultPair).find? (·.name == name)
  return c.type

def noEffect (args : List String) (p : Pool) (heap : Heap H) (l : Label) (s : State H) : Bool :=
  match l with
  | ⟨"send",0,[.call (id+1) 16 0 [],.word 0]⟩ =>
    (args.filterMap identityPair).any fun c =>
      decide (sym p id = some c.name ∧ s.stack.head?.bind (classOf p heap s.world) = some c.type)
  | _ => false

def runtime (args : List String) (d : Interface H) (base : Runtime H) :=
  {base with primitive := fun p l s =>
    if noEffect args p d.heap l s then .ok s else
      match result args p l with
      | some k => (d.produce p l k s).map Subtype.val
      | none => base.primitive p l s}

private theorem same {c d : Contract} (consistent : Identity.consistent args)
    (declared : c ∈ args.filterMap resultPair)
    (other : d ∈ args.filterMap resultPair ++ args.filterMap identityPair)
    (named : c.name = d.name) : c.type = d.type := by
  have all := List.all_eq_true.mp consistent c declared
  have eq := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1 d other
  simpa [named] using eq

private theorem preserves {c : Contract} {heap : Heap H}
    (ok : consistent args) (decl : c ∈ args.filterMap resultPair)
    (named : methodName p l = some c.name) (hit : noEffect args p heap l s) :
    Top p heap c.type s := by
  unfold noEffect at hit
  split at hit
  · obtain ⟨other,mem,info⟩ := List.any_eq_true.mp hit
    obtain ⟨name,top⟩ := of_decide_eq_true info
    have eq : c.name = other.name := by
      simp [methodName,name,guard,Option.bind_eq_some_iff] at named
      exact named.2.symm
    rw [same ok decl (List.mem_append_right _ mem) eq]
    cases h : s.stack with
    | nil => simp [h] at top
    | cons v rest => exact ⟨v,rest,h,by simpa [h] using top⟩
  · contradiction

private def Primitive (p : Pool) (l : Label) : Prop :=
  ∀ {H : Type} (vm : Runtime H) (s : State H),
    advance p vm l s = (false,applyEffect (vm.primitive p l s))

private theorem createOp (h : Identity.creates p l = some k) :
    Primitive p l ∧ ∀ {H : Type} (heap : Heap H) (s : State H), noEffect args p heap l s = false := by
  cases l
  rename_i op e vs
  cases prior : Methods.creates p ⟨op,e,vs⟩ with
  | some kind =>
    simp only [Methods.creates] at prior
    split at prior <;> first | contradiction | exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | none =>
    simp only [Identity.creates,prior] at h
    split at h <;> first | contradiction | exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem sendOp (h : methodName p l = some k) :
    Primitive p l ∧ Identity.creates p l = none := by
  unfold methodName at h
  split at h <;> first | contradiction | exact ⟨fun _ _ => rfl,rfl⟩

variable (d : Interface H)

private theorem typed (prim : Primitive p l) (ask : result args p l = some k)
    (prior : noEffect args p d.heap l s → Top p d.heap k s)
    (go : (step p (runtime args d base) l s).2 = .take n t) :
    Top p d.heap k t := by
  simp only [step,prim (runtime args d base) s] at go
  simp only [runtime,ask] at go
  split at go
  · rename_i hit
    cases go
    exact prior hit
  · cases out : d.produce p l k s with
    | error e => simp [out,Except.map,applyEffect] at go
    | ok value =>
      simp [out,Except.map,applyEffect] at go
      obtain ⟨rfl,rfl⟩ := go
      exact value.property

def protocol (base : Runtime H) (agree : consistent args) :
    Protocol args p (runtime args d base) where
  heap := d.heap
  allocated l k created := by
    intro s n t go
    obtain ⟨prim,off⟩ := createOp (args := args) created
    exact typed d prim (by simp [result,created]) (by simp [off]) go
  returned l c call decl := by
    intro s n t go
    obtain ⟨prim,alloc⟩ := sendOp call
    apply typed d prim _ (preserves agree decl call) go
    cases found : (args.filterMap resultPair).find? (·.name == c.name) with
    | none => exact False.elim (List.find?_eq_none.mp found c decl (by simp))
    | some other =>
      have named : other.name = c.name := by simpa using List.find?_some found
      have eq := same agree decl (List.mem_append_left _ (List.mem_of_find?_eq_some found)) named.symm
      simp only [result,alloc,call,eq]
      change ((args.filterMap resultPair).find? (·.name == c.name)).bind
        (fun r => some r.type) = some other.type
      rw [found]
      rfl
  identical k c valid s top := by
    obtain ⟨v,rest,stack,kind⟩ := top
    obtain ⟨sym,law⟩ := of_decide_eq_true valid
    have active : noEffect args p d.heap c.label s := by
      simp only [noEffect,Call.label,List.any_eq_true,decide_eq_true_eq]
      exact ⟨_,law,sym,by simp [stack,kind]⟩
    change (false,applyEffect ((runtime args d base).primitive p c.label s)) = _
    simp [runtime,active,applyEffect]

end Site.Exec.SameValue.Model
