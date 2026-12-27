import SiteLaws

namespace Site
open Flow

abbrev Step (S : Type) := Label → S → S
variable {S : Type} (step : Step S)

def run (code : Array Label) (s : S) := code.foldl (fun t l => step l t) s

theorem append (a b : Array Label) (s : S) :
    run step (a ++ b) s = run step b (run step a s) := by simp [run]

namespace Pieces

/-! Accumulate one fragment at a time. The representation relates
    physical stack depth n to a logical stream of bytes and values.
    Equal streams can be split across different numbers of operands. -/

structure Interpreter (S : Type) where
  State : Type
  start : S → State
  feed : State → Token → State
  holds : Nat → State → S → Prop
  finish : State → S

variable {step : Step S}

structure Protocol (step : Step S) (d : Interpreter S) (q : Change) : Prop where
  empty : ∀ s, d.holds 0 (d.start s) s
  input : ∀ x ∈ q.before ++ q.after.parts, ∀ n t s, d.holds n t s →
    d.holds (n+1) (x.tokens.foldl d.feed t) (run step x.code s)
  concat : ∀ n t s, n ≥ 2 → d.holds n t s → step (word "concatstrings" n) s = d.finish t
  duplicate : ∀ l bs, q.after = .duplicate l bs → ∀ s,
    step l s = d.finish ((bs.map Token.byte).foldl d.feed (d.start s))

variable {d : Interpreter S} {q : Change}

private theorem supply (ops : Protocol step d q) {xs : List Part}
    (each : ∀ x ∈ xs, x ∈ q.before ++ q.after.parts)
    {s : S} {n t} (init : d.holds n t s) :
    d.holds (n+xs.length) ((xs.flatMap Part.tokens).foldl d.feed t) (run step (inputs xs) s) := by
  induction xs generalizing n t s with
  | nil => exact init
  | cons x xs ih =>
    have next := ops.input x (each x List.mem_cons_self) n t s init
    rw [inputs,append,List.flatMap_cons,List.foldl_append,List.length_cons,
      show n+(xs.length+1) = n+1+xs.length by omega]
    exact ih (fun w h => each w (List.mem_cons_of_mem _ h)) next

theorem concatenate (ops : Protocol step d q) (s : S) {xs : List Part}
    (size : xs.length ≥ 2) (each : ∀ x ∈ xs, x ∈ q.before ++ q.after.parts) :
    run step (join xs) s = d.finish ((xs.flatMap Part.tokens).foldl d.feed (d.start s)) := by
  have held := supply ops each (ops.empty s)
  rw [Nat.zero_add] at held
  rw [join,append]
  exact ops.concat _ _ _ size held

def Ready (step : Step S) (q : Change) :=
  q.before.flatMap Part.tokens = q.after.tokens ∧ q.before.length ≥ 2 ∧
    (∀ xs, q.after = .concat xs → xs.length ≥ 2) ∧ ∃ d, Protocol step d q

theorem equivalent (s : S) (ok : Ready step q) :
    run step q.old s = run step q.new s := by
  obtain ⟨stream,count,target,d,ops⟩ := ok
  rw [Change.old,concatenate ops s count (fun _ h => List.mem_append_left _ h),stream,Change.new]
  cases h : q.after with
  | duplicate l bs => exact (ops.duplicate l bs h s).symm
  | concat xs =>
    exact (concatenate ops s (target xs h)
      (fun x hx => List.mem_append_right _ (by simpa [h,Target.parts] using hx))).symm

end Pieces
end Site
