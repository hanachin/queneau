import OperandContracts
import BodyLaws

/-! The declaration concerns each named load and individual primitive
    steps in a condition. It does not assert that paths, calls, whole
    expressions, exceptions or results on the two sides are equivalent. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack

variable {H : Type}

-- A load can be suspended only if reading it at this point is total,
-- silent, and independent of the caller's operand stack. For ordinary
-- locals and self, use the actual values held by the machine instead.
def Item.Has (p : Pool) (vm : Runtime H) (s : State H) (v : Value) (k : Item) : Prop :=
  match k with
  | .receiver => v = s.self
  | .slot n => s.locals[n]? = some v
  | .nil => v = .nil
  | .zero => v = .integer 0
  | .one => v = .integer 1
  | .literal i => Flow.Machine.literal p i = some v
  | .field _ | .getter _ =>
    ∀ e stack log, along p vm (k.code e) (.live {s with stack} log) =
      .live (put {s with stack} v) log

-- The values are recorded in stack order. Each read has to succeed
-- independently of the other temporary words, including duplicates.
inductive Values (p : Pool) (vm : Runtime H) (s : State H) : List Item → List Value → Prop where
  | nil : Values p vm s [] []
  | cons {k : Item} {v : Value} {ks : List Item} {vs : List Value} :
      k.Has p vm s v → Values p vm s ks vs → Values p vm s (k :: ks) (vs ++ [v])

def Source.Has (p : Pool) (vm : Runtime H) (s : State H) (vs : List Value) (k : Source) :=
  Values p vm s k.items vs

-- A declaration describes the external getter alone. The constants,
-- locals and intermediate stack words have independent evidence.
def Item.Initial (p : Pool) (vm : Runtime H) (k : Item) : Prop :=
  match k with
  | .field _ | .getter _ => ∀ s : State H, ∃ v, k.Has p vm s v
  | .literal i => (Flow.Machine.literal p i).isSome
  | _ => True

def Source.Initial (p : Pool) (vm : Runtime H) (k : Source) :=
  ∀ x ∈ k.items, x.Initial p vm

-- Only a successful primitive executed by this condition can require
-- a preservation premise. A raising primitive never reaches a leaf.
def Source.Preserved (p : Pool) (vm : Runtime H) (l : Label) (k : Source) :=
  Hidden.external p vm l → ∀ s t, vm.primitive p l s = .ok t →
    ∀ x ∈ k.items, ∀ v, x.Has p vm s v → x.Has p vm t v

-- The same taken tests are executed in the same order. An interrupt
-- can raise, or update the world and return with the stack intact.
-- It may not inspect or expose a suspended operand.
structure Checkpoints (p : Pool) (vm : Runtime H) (k : Source) : Prop where
  frame : ∀ s tail, vm.interrupt (Hidden.save s tail) = (vm.interrupt s).map (Hidden.save · tail)
  normal : ∀ s t, vm.interrupt s = .ok t → t.stack = s.stack ∧
    ∀ x ∈ k.items, ∀ v, x.Has p vm s v → x.Has p vm t v

def Tree.Rules (p : Pool) (vm : Runtime H) (k : Source) (tree : Tree) :=
  ∀ l ∈ tree.labels, Hidden.Independent p vm l ∧ k.Preserved p vm l

def Cut.Rules (p : Pool) (vm : Runtime H) (q : Cut) :=
  Operands.Primitives p vm ∧ Checkpoints p vm q.read.key ∧ q.tree.Rules p vm q.read.key

def Cut.Ready (p : Pool) (vm : Runtime H) (s : State H) (q : Cut) :=
  q.Rules p vm ∧ ∃ v, q.read.key.Has p vm s v

end Site.Exec.Hoist
