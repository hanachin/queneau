import Machine

/-! A small semantics for *finite* expressions. W contains all observable
    state and history. E identifies an abrupt exit, including its payload
    and target. Calls are arbitrary deterministic functions of their input.
    The IBF recognizers and their authorization checks live in separate modules. -/
namespace Contexts
open Flow.Machine

inductive Outcome (W E : Type) where
  | ok (value : Value) (world : W)
  | exit (reason : E) (world : W)

variable {W E : Type}
abbrev Use (W E : Type) := Value → W → Outcome W E
abbrev View := Value → Value

def Outcome.bind (p : Outcome W E) (k : Use W E) : Outcome W E :=
  match p with
  | .ok v w => k v w
  | .exit e w => .exit e w

def Outcome.observe (p : Outcome W E) (view : View) : Outcome W E :=
  p.bind fun v w => .ok (view v) w

def truth : View := fun v => .bool v.truth
def isNil : View := fun v => .bool (decide (v = .nil))

-- A view forgets only part of the normal value. Every continuation that
-- receives that view can still inspect the entire world and raise.
theorem contexts_iff (p q : Outcome W E) (view : View) :
    (∀ k : Use W E, p.bind (fun v => k (view v)) = q.bind (fun v => k (view v))) ↔
    p.observe view = q.observe view := by
  constructor
  · exact fun h => h Outcome.ok
  · intro h k
    have lift (x : Outcome W E) :
        x.bind (fun v => k (view v)) = (x.observe view).bind k := by cases x <;> rfl
    rw [lift, lift q, h]

-- In particular the two consumers may themselves differ. At a cut, prove
-- that they respect the incoming view before weakening the producer.
theorem compose {p q : Outcome W E} {f g : Use W E} {input output : View}
    (producer : p.observe input = q.observe input)
    (consumer : ∀ a b w, input a = input b →
      (f a w).observe output = (g b w).observe output) :
    (p.bind f).observe output = (q.bind g).observe output := by
  cases p <;> cases q <;> simp [Outcome.observe, Outcome.bind] at producer
  · obtain ⟨values, rfl⟩ := producer
    exact consumer _ _ _ values
  · obtain ⟨rfl, rfl⟩ := producer
    rfl

-- Here and only here the skipped path is silent. An observable interrupt
-- on that path would have to be compared to the send, not to a pure nil.
def optional (send : Use W E) : Use W E :=
  fun v w => if v = .nil then .ok .nil w else send v w

theorem drop_optional_iff (send : Use W E) (view : View) :
    (∀ v w, (optional send v w).observe view = (send v w).observe view) ↔
    (∀ w, ∃ u, send .nil w = .ok u w ∧ view .nil = view u) := by
  constructor
  · intro h w
    have eq := h .nil w
    cases call : send .nil w <;> simp [optional, call, Outcome.observe, Outcome.bind] at eq
    obtain ⟨values, rfl⟩ := eq
    exact ⟨_, rfl, values⟩
  · intro h v w
    unfold optional
    split
    · subst v
      obtain ⟨u, call, values⟩ := h w
      simp [call, Outcome.observe, Outcome.bind, values]
    · rfl

-- read && read.m versus read&.m. The non-taken tests are silent. Stop
-- represents the skipped path, including its interrupt checkpoints.
def twice (read : W → Outcome W E) (stop use : Use W E) (w : W) :=
  (read w).bind fun v u => if v.truth then (read u).bind use else stop v u

def once (read : W → Outcome W E) (stop use : Use W E) (w : W) :=
  (read w).bind fun v u => if v = .nil then stop v u else use v u

def Stable (read : W → Outcome W E) (left right : Use W E) (w : W) : Prop :=
  ∀ v u, read w = .ok v u →
    v ≠ .bool false ∧
    (v = .nil → left v u = right v u) ∧
    (v.truth = true → read u = .ok v u)

theorem repeat_iff (read : W → Outcome W E) (left right : Use W E) (w : W) :
    (∀ use, twice read left use w = once read right use w) ↔ Stable read left right w := by
  constructor
  · intro all v u first
    have same := all Outcome.ok
    have other := all (fun _ t => .ok .nil t)
    simp only [twice, once, first, Outcome.bind] at same other
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      simp [Value.truth] at same other
      rw [same] at other
      cases other
    · rintro rfl
      exact same
    · intro t
      have ne : v ≠ .nil := by rintro rfl; contradiction
      simp [t, ne] at same
      cases next : read u <;> rw [next] at same <;> exact same
  · intro stable use
    unfold twice once
    cases first : read w with
    | exit => rfl
    | ok v u =>
      obtain ⟨nf, skipped, hit⟩ := stable v u first
      by_cases t : v.truth = true
      · have ne : v ≠ .nil := by rintro rfl; contradiction
        simp [Outcome.bind, t, ne, hit t]
      · have n : v = .nil := by
          cases v <;> simp_all [Value.truth]
        subst v
        exact skipped rfl

-- Boundary cases. Nat records a visible effect, Unit tags an abrupt exit.
private def responds : Use Nat Unit := fun _ w => .ok (.bool false) w

example : ∀ v w, (optional responds v w).observe truth = (responds v w).observe truth :=
  (drop_optional_iff _ _).mpr fun _ => ⟨_, rfl, rfl⟩

example : (optional responds .nil 0).observe isNil ≠ (responds .nil 0).observe isNil := by
  intro h
  cases h

example : (optional responds .nil 0).observe id ≠ (responds .nil 0).observe id := by
  intro h
  cases h

example : (Outcome.ok (E := Unit) .nil 0).observe truth ≠
    (Outcome.ok (.bool false) 1).observe truth := by
  intro h
  cases h

example : (Outcome.ok (E := Unit) .nil 0).observe truth ≠
    (Outcome.exit () 0).observe truth := by
  intro h
  cases h

-- An initial cache fill can change the world. A counter on every read
-- violates the law even when it always returns the same reference.
private def cached (_ : Bool) : Outcome Bool Unit := .ok (.ref 7) true
private def counted (w : Nat) : Outcome Nat Unit := .ok (.ref 7) (w + 1)

example (stop use : Use Bool Unit) :
    twice cached stop use false = once cached stop use false := by
  apply (repeat_iff _ _ _ _).mpr _ use
  intro v u first
  cases first
  exact ⟨by decide, by simp, fun _ => rfl⟩

example : twice counted Outcome.ok Outcome.ok 0 ≠ once counted Outcome.ok Outcome.ok 0 := by
  intro h
  cases h

-- The nil path needs no cache law but a different number of observable
-- checkpoints still distinguishes the two executions.
private def miss (w : Nat) : Outcome Nat Unit := .ok .nil w
private def poll : Use Nat Unit := fun v w => .ok v (w + 1)

example : twice miss poll Outcome.ok 0 ≠
    once miss (fun v w => (poll v w).bind poll) Outcome.ok 0 := by
  intro h
  cases h

#print axioms contexts_iff
#print axioms compose
#print axioms drop_optional_iff
#print axioms repeat_iff
end Contexts
