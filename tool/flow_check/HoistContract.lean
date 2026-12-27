import OperandContracts
import BodyLaws

/-! The declaration concerns one named load and individual primitive
    steps in a condition. It does not assert that paths, calls, whole
    expressions, exceptions or results on the two sides are equivalent. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack

variable {H : Type}

-- A load can be suspended only if reading it at this point is total,
-- silent, and independent of the caller's operand stack. For ordinary
-- locals and self, use the actual values held by the machine instead.
def Source.Has (p : Pool) (vm : Runtime H) (s : State H) (v : Value) (k : Source) : Prop :=
  match k with
  | .receiver => v = s.self
  | .slot n => s.locals[n]? = some v
  | .field _ | .getter _ =>
    ∀ e stack log, along p vm (k.code e) (.live {s with stack} log) =
      .live (put {s with stack} v) log

-- Only a successful primitive executed by this condition can require
-- a preservation premise. A raising primitive never reaches a leaf.
def Source.Preserved (p : Pool) (vm : Runtime H) (l : Label) (k : Source) :=
  Hidden.external p vm l → ∀ s t v, vm.primitive p l s = .ok t →
    k.Has p vm s v → k.Has p vm t v

def Source.Initial (p : Pool) (vm : Runtime H) (k : Source) :=
  ∀ s : State H, (∀ n, k = .slot n → n < s.locals.size) → ∃ v, k.Has p vm s v

def Tree.Rules (p : Pool) (vm : Runtime H) (k : Source) (tree : Tree) :=
  ∀ l ∈ tree.labels, Hidden.Independent p vm l ∧ k.Preserved p vm l

def Cut.Rules (p : Pool) (vm : Runtime H) (q : Cut) :=
  Operands.Primitives p vm ∧ q.tree.Rules p vm q.read.key

def Cut.Ready (p : Pool) (vm : Runtime H) (s : State H) (q : Cut) :=
  q.Rules p vm ∧ ∃ v, q.read.key.Has p vm s v

end Site.Exec.Hoist
