import BodyRelay

/-! Values that can reach a specific successor. Ruby branches distinguish
    nil, false and all truthy values. A filter is used only after proving
    that the branch actually observed the value whose origin we seek. -/
namespace Site.Exec.Stack.Lineage
open Flow Flow.Machine Origin Local

structure Cases where
  absent : Bool := true
  negative : Bool := true
  positive : Bool := true
  deriving DecidableEq, Hashable, Repr

def Cases.includes (g : Cases) : Value → Bool
  | .nil => g.absent
  | .bool false => g.negative
  | _ => g.positive

def Cases.Only (g : Cases) (P : Value → Prop) (v : Value) := g.includes v → P v

def Cases.inter (g h : Cases) : Cases :=
  ⟨g.absent && h.absent,g.negative && h.negative,g.positive && h.positive⟩

theorem Cases.both {g h : Cases} {v : Value} (left : g.includes v) (right : h.includes v) :
    (g.inter h).includes v := by
  cases v with
  | bool b => cases b <;> exact Bool.and_eq_true_iff.mpr ⟨left,right⟩
  | _ => exact Bool.and_eq_true_iff.mpr ⟨left,right⟩

def follows (op : Op) (pc : Nat) (v : Value) :=
  if Flow.Machine.branch op.label.opcode v then op.dest.getD (nextPC op) == pc else nextPC op == pc

def possibilities (op : Op) (pc : Nat) : Cases :=
  ⟨follows op pc .nil,follows op pc (.bool false),follows op pc (.bool true)⟩

theorem covers (op : Op) (pc : Nat) (v : Value) :
    (possibilities op pc).includes v = follows op pc v := by
  cases v with
  | bool b => cases b <;> rfl
  | nil => rfl
  | _ => simp [possibilities,Cases.includes,follows,Flow.Machine.branch,Value.truth]

def conditional (l : Label) :=
  (l.opcode == "branchif" || l.opcode == "branchunless" || l.opcode == "branchnil") &&
    l.operands.isEmpty

-- A local can be reloaded or assigned via dup before a branch.
-- Short-circuit operators duplicate the top and keep the lower copy.
def viewed (b : Body) (pc : Nat) : Cell → Bool
  | .slot n => tested n (traceTest b pc) && preceding b (fun _ => true) (traceTest b pc) pc
  | .stack 0 =>
    let event := ((before b pc).map fun op => op.label.event).getD 0
    preceding b (fun _ => true) [plain "dup" event] pc
  | .stack _ => false

def restrict (b : Body) (op : Op) (pc : Nat) (cell : Cell) : Cases :=
  if conditional op.label && viewed b op.pc cell then possibilities op pc else {}

variable {H : Type} {p : Pool} {rt : Runtime H} {s t u : State H} {k pc i : Nat}
  {op : Op} {v : Value} {a : Image} {host : Host H} {init : Process H} {current previous : Cell}

theorem edgeValue {xs : List Value} (kind : conditional op.label) (top : s.stack = v :: xs)
    (go : (step p rt op.label s).2 = .take k t)
    (dest : (if k == 0 then op.dest.getD (nextPC op) else nextPC op) = pc) :
    (possibilities op pc).includes v := by
  rw [covers]
  unfold follows
  simp only [conditional,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff] at kind
  obtain ⟨name,empty⟩ := kind
  by_cases taken : Flow.Machine.branch op.label.opcode v
  · rw [if_pos taken]
    have first : k = 0 := by
      rcases name with (h|h)|h <;> rw [h] at taken <;>
        simp [step,Flow.Machine.advance,h,empty,top,taken,applyEffect] at go
      all_goals split at go <;> cases go <;> rfl
    simpa [first] using dest
  · rw [if_neg taken]
    have other : k = 1 := by
      rcases name with (h|h)|h <;> rw [h] at taken <;>
        simp [step,Flow.Machine.advance,h,empty,top,taken] at go
      all_goals exact go.1.symm
    simpa [other] using dest

private theorem locations {l : Label} (kind : conditional l) :
    (∀ j, fromCell l (.slot j) = some (.slot j)) ∧
    fromCell l (.stack 0) = some (.stack 1) := by
  obtain ⟨name,e,args⟩ := l
  simp [conditional] at kind
  obtain ⟨cond,rfl⟩ := kind
  rcases cond with (rfl|rfl)|rfl <;> exact ⟨fun _ => rfl,rfl⟩

private theorem observed (beginning : Started a init) (seen : At a host init i op.pc s)
    (calls : Scope.Opaque a host) (kind : conditional op.label)
    (checked : viewed (atIndex a i) op.pc current)
    (rel : fromCell op.label current = some previous)
    (value : previous.get s = some v) : ∃ rest, s.stack = v :: rest := by
  cases current with
  | slot n =>
    rw [(locations kind).1] at rel
    cases rel
    obtain ⟨test,trace⟩ := Bool.and_eq_true_iff.mp checked
    rw [← calls i] at trace
    obtain ⟨w,rest,top,localEq⟩ := same_slot (past beginning seen trace) test
    exact ⟨rest,Option.some.inj (localEq.symm.trans value) ▸ top⟩
  | stack d =>
    cases d with
    | succ => contradiction
    | zero =>
      rw [(locations kind).2] at rel
      cases rel
      simp only [viewed] at checked
      rw [← calls i] at checked
      cases past beginning seen checked with
      | step _ _ go _ =>
        simp [plain,step,Flow.Machine.advance] at go
        split at go
        · rename_i w rest stack
          simp [stack] at go
          obtain ⟨rfl,rfl⟩ := go
          simp [Cell.get] at value
          cases value; exact ⟨_,rfl⟩
        · contradiction

theorem onPath (beginning : Started a init) (seen : At a host init i op.pc s)
    (calls : Scope.Opaque a host) (rel : fromCell op.label current = some previous)
    (value : previous.get s = some v)
    (go : (step a.pool (host.vm i) op.label s).2 = .take k t)
    (dest : (if k == 0 then op.dest.getD (nextPC op) else nextPC op) = pc) :
    (restrict (atIndex a i) op pc current).includes v := by
  unfold restrict
  split
  · rename_i h
    obtain ⟨kind,checked⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,top⟩ := observed beginning seen calls kind checked rel value
    exact edgeValue kind top go dest
  · cases v with
    | bool b => cases b <;> rfl
    | _ => rfl

end Site.Exec.Stack.Lineage
