import BodyMachine
import SiteEffects

/-! Contracts shared by straight operand evaluation and conditions
    evaluated with a suspended operand beneath the temporary stack. -/
namespace Site.Exec.Stack
open Flow Flow.Machine

variable {H : Type}

namespace Operands

def Delta (take give : Nat) (s t : State H) :=
  t.self = s.self ∧ take ≤ s.stack.length ∧
    ∃ vs, vs.length = give ∧ t.stack = vs ++ s.stack.drop take

-- Only the unmodelled primitive is constrained. Core loads and dup
-- below are proved directly from their word-machine implementation.
def Primitives (p : Pool) (vm : Runtime H) :=
  ∀ l take give, effect l = some (take,give) → ∀ s t,
    vm.primitive p l s = .ok t → Delta take give s t

end Operands

namespace Hidden

def save (s : State H) (xs : List Value) := {s with stack := s.stack ++ xs}

def external (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ s, Flow.Machine.advance p vm l s = (false,applyEffect (vm.primitive p l s))

def Independent (p : Pool) (vm : Runtime H) (l : Label) :=
  external p vm l → ∀ n m, Operands.effect l = some (n,m) → ∀ s xs, n ≤ s.stack.length →
    vm.primitive p l (save s xs) = (vm.primitive p l s).map (save · xs)

end Hidden
end Site.Exec.Stack
