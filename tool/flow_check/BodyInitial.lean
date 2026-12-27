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

end Local
end Site.Exec.Stack
