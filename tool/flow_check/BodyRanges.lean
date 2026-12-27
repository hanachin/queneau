import BodyAliases

/-! Decompose an inclusive slice. Loading the start and reserving a
    range may mutate the world or raise. The actual values for -1 and
    nil are different and decode to different endpoints. Only the
    subsequent indexing operation observes the normalized coordinates. -/
namespace Site.Exec.Stack.Ranges
open Flow Flow.Machine

variable {H : Type} {p : Pool} {vm : Runtime H}

def endpoint : Option Int → Value
  | some n => .integer n
  | none => .nil

-- The reference encodes a private, short-lived range. All visible
-- allocation effects are in reserve. In particular, the endpoint
-- must not remain reachable after the indexing operation.
structure Storage (H : Type) where
  reserve : Int → State H → Except (Value × State H) H
  address : H → Int → Option Int → Value
  decode : H → Value → Option (Int × Option Int)
  roundtrip : ∀ h x y, decode h (address h x y) = some (x,y)

def reserved (r : Storage H) (x : Int) (y : Option Int) (s : State H) : Aliases.Reply H :=
  match r.reserve x s with
  | .ok h => .ok (put {s with world := h} (r.address h x y))
  | .error (e,t) => .error (.raised e t)

structure Protocol (p : Pool) (vm : Runtime H) where
  ranges : Storage H
  eligible : Value → Prop
  length : H → Value → Nat
  select : Value → Option (Nat × Nat) → State H → Aliases.Reply H
  create : ∀ x y s, vm.primitive p (word "newrange" 0)
    (put (put s (.integer x)) (endpoint y)) = reserved ranges x y s
  index : ∀ r v s x y, eligible r → ranges.decode s.world v = some (x,y) →
    vm.primitive p (send "[]" 1) (put (put s r) v) =
      select r (sliceBounds (length s.world r) x y) s

def Input (d : Protocol p vm) : Batch H → Prop
  | .stop .. => True
  | .live t _ => ∃ x r rest, t.stack = .integer x :: r :: rest ∧ d.eligible r

def minus (p : Pool) := decide (Machine.literal p (atomId minusOne) = some (.integer (-1)))

theorem ranges {s : State H} {log : History} {l : Label}
    (d : Protocol p vm) (last : minus p)
    (typed : Input d (scalar p vm l (.live s log))) :
    Nonempty (SliceProtocol (scalar p vm) (.dynamic l) (.live s log)) := by
  have ready : Machine.literal p (atomId minusOne) = some (.integer (-1)) := of_decide_eq_true last
  have stops : ∀ b : Bool, Site.run (scalar p vm) ((Slice.dynamic l).range b) (.live s log) =
      scalar p vm (word "newrange" 0) (scalar p vm
        (if b then plain "putnil" else word "putobject" (atomId minusOne))
        (scalar p vm l (.live s log))) := fun _ => rfl
  cases seen : scalar p vm l (.live s log) with
  | stop e history =>
    exact ⟨⟨0,0,fun _ => .stop e history,fun _ => .stop e history,
      by rw [stops,seen]; rfl, by rw [stops,seen]; rfl,fun _ => rfl⟩⟩
  | live t history =>
    rw [seen] at typed
    obtain ⟨x,r,rest,stack,ok⟩ := typed
    let base := {t with stack := rest}
    have same : t = put (put base r) (.integer x) := by
      change t = {t with stack := .integer x :: r :: rest}
      rw [← stack]
    let make := fun y => Aliases.finish history (reserved d.ranges x y (put base r))
    have stop (b : Bool) :
        Site.run (scalar p vm) ((Slice.dynamic l).range b) (.live s log) =
          make (if b then none else some (-1)) := by
      rw [stops,seen,same]
      have next : scalar p vm (if b then plain "putnil" else word "putobject" (atomId minusOne))
          (.live (put (put base r) (.integer x)) history) =
          .live (put (put (put base r) (.integer x)) (endpoint (if b then none else some (-1)))) history := by
        cases b <;> simp [step,Flow.Machine.advance,scalar,word,plain,endpoint,put,ready,record]
      rw [next]
      change Aliases.finish history (vm.primitive p (word "newrange" 0) _) = _
      rw [d.create]
    cases fresh : d.ranges.reserve x (put base r) with
    | error err =>
      obtain ⟨e,u⟩ := err
      refine ⟨⟨0,x,make,fun _ => .stop (.raised e u) history,stop false,stop true,?_⟩⟩
      intro y
      simp only [make,reserved,fresh]; rfl
    | ok h =>
      let take := fun bounds => Aliases.finish history (d.select r bounds {base with world := h})
      refine ⟨⟨d.length h r,x,make,take,stop false,stop true,?_⟩⟩
      intro y
      simp only [make,reserved,fresh]
      change Aliases.finish history (vm.primitive p (send "[]" 1)
        (put (put {base with world := h} r) (d.ranges.address h x y))) = _
      rw [d.index _ _ _ _ _ ok (d.ranges.roundtrip h x y)]

end Site.Exec.Stack.Ranges
