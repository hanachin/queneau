import BodyPieceState

/-! Build the array from the concrete stack. For each constant establish
    its individual inspection bytes. The contract for Array#to_s sees
    the actual elements of the newly allocated array in their order. -/
namespace Site.Exec.Stack.Interpolation
open Flow Flow.Machine Pieces.Elements

variable {H : Type} {d : Strings H} {p : Pool} {vm : Runtime H}

theorem load {v : Value} {l : Label} (ok : Pieces.value p l = some v) (s : State H) (log : History) :
    scalar p vm l (.live s log) = .live (put s v) log := by
  unfold Pieces.value at ok
  split at ok
  · simp [scalar,step,Flow.Machine.advance,record,put,ok]
  all_goals cases ok <;> rfl

structure Arrays (d : Strings H) (p : Pool) (vm : Runtime H) where
  inspectValue : Value → Option Bytes
  contents : Value → Option (List Value)
  fixed : ∀ v bs, inspect p (.known v) = some bs → inspectValue v = some bs
  duplicate : ∀ l bs, template p l = some bs → ∀ s,
    ∃ v, vm.primitive p l s = .ok (put s v) ∧ d.fixed v = some bs
  string : ∀ v bs text, d.fixed v = some bs → quoted bs = some text → inspectValue v = some text
  pack : ∀ (vs : List Value) s e, ∃ v,
    vm.primitive p (word "newarray" vs.length e) (Text.view s vs) = .ok (put s v) ∧ contents v = some vs
  copy : ∀ i vs, members p i = some vs → ∀ s e, ∃ v,
    vm.primitive p (word "duparray" i e) s = .ok (put s v) ∧ contents v = some vs
  convert : ∀ v vs parts, contents v = some vs → vs.mapM inspectValue = some parts →
    ∀ s, ∃ w, vm.primitive p Text.convertTop (put s v) = .ok (put s w) ∧
      d.fixed w = some (brackets parts)

namespace Arrays
variable (a : Arrays d p vm)

private theorem primitive {l : Label} {s t : State H}
    (call : vm.primitive p l s = .ok t)
    (external : Flow.Machine.advance p vm l s = (false,applyEffect (vm.primitive p l s))) (log : History) :
    scalar p vm l (.live s log) = .live t log := by
  simp [scalar,step,external,call,applyEffect,record]

theorem item {l : Label} {i : Item} {bs : Bytes}
    (found : Pieces.Elements.load p l = some i) (repr : inspect p i = some bs)
    (s : State H) (log : History) :
    ∃ v, a.inspectValue v = some bs ∧ scalar p vm l (.live s log) = .live (put s v) log := by
  unfold Pieces.Elements.load at found
  cases h : Pieces.value p l with
  | some v =>
    simp [h] at found
    subst i
    exact ⟨v,a.fixed v bs repr,Interpolation.load h s log⟩
  | none =>
    simp [h] at found
    obtain ⟨str,t,rfl⟩ := found
    obtain ⟨v,call,fixed⟩ := a.duplicate _ _ t s
    refine ⟨v,a.string v str bs fixed repr,primitive call ?_ log⟩
    simp [template,guard,Option.bind_eq_some_iff] at t
    have any : l.opcode = "dupstring" ∨ l.opcode = "dupchilledstring" :=
      (Classical.em (l.opcode = "dupstring")).imp_right t.1
    cases l
    rcases any with r | r <;> simp only at r <;> subst_vars <;> rfl

theorem items {xs : List Label} {itemsList : List Item} {parts : List Bytes}
    (found : xs.mapM (Pieces.Elements.load p) = some itemsList)
    (repr : itemsList.mapM (inspect p) = some parts) (s : State H) (log : History) :
    ∃ vs : List Value, vs.mapM a.inspectValue = some parts ∧ vs.length = xs.length ∧
      Site.run (scalar p vm) xs.toArray (.live s log) = .live (Text.view s vs) log := by
  induction xs generalizing itemsList parts s with
  | nil =>
    simp at found
    subst itemsList
    simp at repr
    subst parts
    exact ⟨[],rfl,rfl,rfl⟩
  | cons l xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at found
    obtain ⟨i,h,rest,t,rfl⟩ := found
    simp [List.mapM_cons,Option.bind_eq_some_iff] at repr
    obtain ⟨b,hb,more,hm,rfl⟩ := repr
    obtain ⟨v,inspect,first⟩ := a.item h hb s log
    obtain ⟨vs,look,size,tail⟩ := ih t hm (put s v)
    refine ⟨v :: vs,by simp [List.mapM_cons,inspect,look],by simp [size],?_⟩
    rw [show (l :: xs).toArray = #[l] ++ xs.toArray by simp,Site.append]
    change Site.run _ _ (scalar p vm l (.live s log)) = _
    rw [first,tail]
    simp [Text.view,put]

theorem known {vs : List Value} {parts : List Bytes}
    (ok : (vs.map Item.known).mapM (inspect p) = some parts) :
    vs.mapM a.inspectValue = some parts := by
  induction vs generalizing parts with
  | nil => exact ok
  | cons v vs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,more,k,rfl⟩ := ok
    have rest : vs.mapM a.inspectValue = some more := ih (by simpa using k)
    simp [List.mapM_cons,a.fixed v b h,rest]

theorem create {xs : List Label} {l : Label} {bs : Bytes}
    (valid : Pieces.Elements.render p xs l = some bs) (s : State H) (log : History) :
    ∃ v vs parts, Site.run (scalar p vm) (xs.toArray ++ #[l]) (.live s log) = .live (put s v) log ∧
      a.contents v = some vs ∧ vs.mapM a.inspectValue = some parts ∧ bs = brackets parts := by
  simp [Pieces.Elements.render,Option.bind_eq_some_iff] at valid
  obtain ⟨itemsList,data,parts,repr,rfl⟩ := valid
  unfold unpack at data
  split at data
  · rename_i e n
    simp [guard,Option.bind_eq_some_iff] at data
    obtain ⟨rfl,found⟩ := data
    obtain ⟨vs,inspect,size,ran⟩ := a.items found repr s log
    obtain ⟨v,call,object⟩ := a.pack vs s e
    refine ⟨v,vs,parts,?_,object,inspect,rfl⟩
    rw [Site.append,ran,← size]
    exact primitive call rfl log
  · rename_i e i _
    simp [guard,Option.bind_eq_some_iff] at data
    obtain ⟨rfl,vs,found,rfl⟩ := data
    obtain ⟨v,call,object⟩ := a.copy i vs found s e
    exact ⟨v,vs,parts,primitive call rfl log,object,a.known repr,rfl⟩
  · contradiction

end Arrays
end Site.Exec.Stack.Interpolation
