import BodyPieceFrames
import BodyContext

/-! A retained expression is evaluated in the actual reached state.
    No assumptions about the entry locals or its return type are needed. -/
namespace Site.Exec.Stack.Interpolation

def scheme : Context.Scheme Pieces.Change where
  inspect args a _ _ _
    | .law _ (.interpolation q) _ _ => do
      guard (q.valid args a.pool)
      return q
    | _ => none
  requires _ a host _ _ i q := ∃ d, Laws d a.pool (host.vm i) q
  sound := by
    intro H args a root i pc part r host s t x check init seen calls req log
    split at check
    · simp [guard,Option.bind_eq_some_iff] at check
      obtain ⟨ok,rfl⟩ := check
      obtain ⟨d,ops⟩ := req
      exact observed ops ok
    · contradiction

end Site.Exec.Stack.Interpolation
