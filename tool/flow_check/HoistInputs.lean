import FrameShape
import BodyFallback
import HoistValues

/-! Each suspended local must have a loadable slot, without requiring
    a particular type, truth value or definition. Prefer the existing
    source analysis, then fall back to a slot-presence invariant. -/
namespace Site.Exec.Stack.Context
open Flow Flow.Machine Origin

inductive Suspended where
  | known (slot : Nat) (evidence : Binding.Variable)
  | present (slot : Nat)

def Suspended.inspect (a : Image) (root i pc n : Nat) : Option (List Suspended) :=
  match Binding.variableAt a root i n pc with
  | some f => some [.known n f]
  | none => if FrameShape.admits a root i pc then some [.present n] else none

def Suspended.requires {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat) :
    Suspended → Prop
  | .known n f => f.Holds a host s x i n (fun _ => True)
  | .present n => Local.Effects a host i n FrameShape.present ∧ s.locals[n]?.isSome

theorem Suspended.available {H : Type} {a : Image} {root i pc x : Nat}
    {host : Host H} {s t : State H} {cut : Hoist.Cut} {rs : List Suspended}
    (ok : collect (Suspended.inspect a root i pc) cut.read.key.slots = some rs)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (claims : ∀ r ∈ rs, r.requires a host s x i) :
    ∀ n ∈ cut.read.key.slots, t.locals[n]?.isSome := by
  intro n mem
  obtain ⟨zs,valid,inside⟩ := contained ok mem
  unfold inspect at valid
  split at valid
  · rename_i f known
    cases valid
    have data := claims (.known n f) (inside _ List.mem_cons_self)
    obtain ⟨v,read,_⟩ := Binding.variable_value (property := fun _ => True) known init seen calls data
    exact Option.isSome_iff_exists.mpr ⟨v,read⟩
  · split at valid
    · rename_i admitted
      cases valid
      have data := claims (.present n) (inside _ List.mem_cons_self)
      exact Option.isSome_iff_exists.mpr (FrameShape.available admitted init seen calls data.1 data.2)
    · contradiction

end Site.Exec.Stack.Context
