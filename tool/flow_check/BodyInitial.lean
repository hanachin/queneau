import BodyLocals

/-! Positional binding fills the non-parameter suffix with nil.
    A required local from that suffix is a fact about entry, even
    for a method with defaults and a trailing *rest. -/
namespace Site.Exec.Stack
open Flow Flow.Machine

namespace Local

def initialized (sig : Array Nat × Nat) (n : Nat) :=
  match sig.1.toList with
  | [1,_,size,_,_,0,_] => decide (n < sig.2 - size)
  | _ => false

variable {H : Type} {sig : Array Nat × Nat} {xs : List Value} {d : Router H}
  {w u : H} {pos n : Nat} {locals : Array Value}

private theorem trailing (values : List Value) {k : Nat} (within : n < k) :
    ((values ++ List.replicate k Value.nil).reverse.toArray)[n]? = some .nil := by
  rw [List.getElem?_toArray,List.reverse_append,List.reverse_replicate,
    List.getElem?_append_left (by simpa),List.getElem?_replicate]
  simp [within]

theorem positional_nil (inside : initialized sig n)
    (made : bindPositional sig xs = some (pos,locals)) : locals[n]? = some .nil := by
  obtain ⟨fields,slots⟩ := sig
  simp only [bindPositional] at made
  split at made
  · rename_i flags size lead opt block data
    simp [guard,Option.bind_eq_some_iff,-List.reverse_append] at made
    simp [initialized,data] at inside
    obtain ⟨_,⟨_,_,_,cap⟩,_,rfl⟩ := made
    exact trailing _ (by omega)
  · contradiction

theorem rest_nil (inside : initialized sig n)
    (made : bindRest d sig xs w = some (pos,locals,u)) : locals[n]? = some .nil := by
  obtain ⟨fields,slots⟩ := sig
  simp only [bindRest] at made
  split at made
  · rename_i flags size lead opt block data
    simp [guard,Option.bind_eq_some_iff,-List.reverse_append] at made
    simp [initialized,data] at inside
    obtain ⟨_,_,id,world,_,_,rfl,_⟩ := made
    rw [show Value.ref id :: List.replicate (slots-size) Value.nil =
        [Value.ref id] ++ List.replicate (slots-size) Value.nil from rfl,
        ← List.append_assoc,← List.append_assoc]
    exact trailing _ inside
  · contradiction

theorem method_nil (inside : initialized sig n)
    (made : bindMethod d sig xs w = some (pos,locals,u)) : locals[n]? = some .nil := by
  unfold bindMethod at made
  split at made
  · rename_i ord ls bound
    cases made
    exact positional_nil inside bound
  · exact rest_nil inside made

-- Unlike ordinal, this also names an optional positional argument.
-- Its slot is nil on entry if omitted. The default expression runs
-- only after the entry PC has been selected.
def position (sig : Array Nat × Nat) (n : Nat) : Option Nat := do
  let (fields,slots) := sig
  let [kind,_,size,lead,opt,_,_] := fields.toList | none
  guard ((kind == 1 || kind == 2) && lead+opt ≤ size && size ≤ slots &&
    n < slots && slots-1-n < lead+opt)
  return slots-1-n

variable {k : Nat}

private theorem padded (j : Nat) (values : List Value) (len : Nat)
    (fits : values.length ≤ len) (lt : j < len) :
    (values ++ List.replicate (len-values.length) Value.nil)[j]? =
      some (values[j]?.getD Value.nil) := by
  by_cases h : j < values.length
  · rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (by omega),List.getElem?_replicate,List.getElem?_eq_none (by omega)]
    simp [show j-values.length < len-values.length by omega]

theorem positional_value (atSlot : position sig n = some k)
    (made : bindPositional sig xs = some (pos,locals)) :
    locals[n]? = some (xs[k]?.getD .nil) := by
  obtain ⟨fields,slots⟩ := sig
  simp only [position,bindPositional] at atSlot made
  split at made
  · rename_i flags size lead opt block data
    rw [data] at atSlot
    simp [guard,Option.bind_eq_some_iff,-List.reverse_append] at atSlot made
    obtain ⟨⟨sum,cap,less,lt⟩,rfl⟩ := atSlot
    obtain ⟨_,⟨_,_,_,hi⟩,_,rfl⟩ := made
    rw [List.getElem?_toArray,List.getElem?_reverse (by simp; omega)]
    simp only [List.length_append,List.length_replicate]
    rw [show xs.length + (slots-xs.length) = slots by omega]
    exact padded _ _ _ (by omega) (by omega)
  · contradiction

theorem rest_value (atSlot : position sig n = some k)
    (made : bindRest d sig xs w = some (pos,locals,u)) :
    locals[n]? = some (xs[k]?.getD .nil) := by
  obtain ⟨fields,slots⟩ := sig
  simp only [position,bindRest] at atSlot made
  split at made
  · rename_i flags size lead opt block data
    rw [data] at atSlot
    simp [guard,Option.bind_eq_some_iff,-List.reverse_append] at atSlot made
    obtain ⟨⟨sum,cap,less,lt⟩,rfl⟩ := atSlot
    obtain ⟨_,⟨sz,_,_⟩,id,world,_,_,rfl,_⟩ := made
    rw [List.getElem?_toArray,List.getElem?_reverse (by simp; omega)]
    simp only [List.length_append,List.length_take,List.length_replicate,List.length_cons]
    have eq : min (lead+opt) xs.length + (lead+opt-xs.length + (slots-size+1)) = slots := by omega
    rw [eq,← List.append_assoc,List.getElem?_append_left (by simp; omega)]
    rw [show lead+opt-xs.length = lead+opt-(xs.take (lead+opt)).length by simp; omega,
      padded _ _ _ (by simp; omega) lt,List.getElem?_take_of_lt lt]
  · contradiction

theorem method_value (atSlot : position sig n = some k)
    (made : bindMethod d sig xs w = some (pos,locals,u)) :
    locals[n]? = some (xs[k]?.getD .nil) := by
  unfold bindMethod at made
  split at made
  · rename_i ord ls bound
    cases made
    exact positional_value atSlot bound
  · exact rest_value atSlot made

end Local
end Site.Exec.Stack
