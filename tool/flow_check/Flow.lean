import Std

/-! Strong bisimulation for ordered, labelled control-flow graphs.
    PCs are sparse MRI word offsets. We do not run or decode bytecode here. -/
namespace Flow

inductive Operand where
  | word (value : Nat)
  | call (methodId flags argc : Nat) (keywords : List Nat)
  deriving DecidableEq

structure Label where
  opcode : String
  event : Nat
  operands : List Operand
  deriving DecidableEq

structure Node where
  label : Label
  edges : List Nat
  deriving DecidableEq

abbrev Graph := List (Nat × Node)
abbrev Relation := List (Nat × Nat)

/-- The manifest comes from comparing the normalized ISeq records, independently
    of which graphs and relation rows the search returned. -/
structure Request where
  count : Nat
  changed : List Nat
  graphs : List (Nat × (Graph × Graph))
  witness : List (Nat × Relation)

def wellFormed (g : Graph) : Bool :=
  decide (g.map Prod.fst).Nodup &&
  g.all fun (_, n) => n.edges.all fun dst => (g.lookup dst).isSome

def checkEdges (r : Relation) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide ((x,y) ∈ r) && checkEdges r xs ys
  | _, _ => false

def checkRow (a b : Graph) (r : Relation) (pair : Nat × Nat) : Bool :=
  match a.lookup pair.1, b.lookup pair.2 with
  | some u, some v => decide (u.label = v.label) && checkEdges r u.edges v.edges
  | _, _ => false

def checkGraph (a b : Graph) (r : Relation) : Bool :=
  wellFormed a && wellFormed b && decide ((0,0) ∈ r) && r.all (checkRow a b r)

def checkIndex (req : Request) (i : Nat) : Bool :=
  match req.graphs.lookup i, req.witness.lookup i with
  | some (a,b), some r => checkGraph a b r
  | _, _ => false

def check (req : Request) : Bool :=
  !req.changed.isEmpty && decide req.changed.Nodup &&
  decide (req.graphs.map Prod.fst = req.changed) &&
  decide (req.witness.map Prod.fst = req.changed) &&
  req.changed.all fun i => decide (i < req.count) && checkIndex req i

/-- Each choice of successor either fails on both sides or stays in r.
    This includes the order of the taken and fall-through edges. -/
def Linked (r : Relation) (x y : Option Nat) : Prop :=
  Option.Rel (fun i j => (i,j) ∈ r) x y

structure Strong (a b : Graph) (r : Relation) : Prop where
  entry : (0,0) ∈ r
  step : ∀ x y, (x,y) ∈ r → ∃ u v : Node,
    a.lookup x = some u ∧ b.lookup y = some v ∧
    u.label = v.label ∧ u.edges.length = v.edges.length ∧
    ∀ k : Nat, Linked r u.edges[k]? v.edges[k]?

theorem edges_sound {r : Relation} {xs ys : List Nat}
    (ok : checkEdges r xs ys = true) :
    xs.length = ys.length ∧ ∀ k : Nat, Linked r xs[k]? ys[k]? := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, fun k => by simp [Linked]⟩
    | cons => simp [checkEdges] at ok
  | cons x xs ih =>
    cases ys with
    | nil => simp [checkEdges] at ok
    | cons y ys =>
      simp only [checkEdges, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨len, rest⟩ := ih ok.2
      refine ⟨by simp [len], ?_⟩
      intro k
      cases k with
      | zero => exact .some ok.1
      | succ i => exact rest i

theorem graph_sound {a b : Graph} {r : Relation} (ok : checkGraph a b r = true) :
    Strong a b r := by
  simp only [checkGraph, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.2, ?_⟩
  intro x y hxy
  have h := ok.2 (x,y) hxy
  simp only [checkRow] at h
  split at h
  · rename_i u v hu hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨u, v, hu, hv, h.1, edges_sound h.2⟩
  · contradiction

private theorem edges_complete {r : Relation} {xs ys : List Nat}
    (len : xs.length = ys.length) (next : ∀ k : Nat, Linked r xs[k]? ys[k]?) :
    checkEdges r xs ys = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have head := next 0
      simp only [List.getElem?_cons_zero, Linked] at head
      cases head with
      | some rel =>
        have tail := ih (ys := ys) (by simpa using len) (fun k => next (k+1))
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rel, tail⟩

/-- Check even unreachable nodes for ambiguous PCs and dangling edges. -/
def ValidGraph (g : Graph) : Prop :=
  (g.map Prod.fst).Nodup ∧
    ∀ row ∈ g, ∀ pc ∈ row.2.edges, ∃ n, g.lookup pc = some n

theorem shape {g : Graph} : wellFormed g = true ↔ ValidGraph g := by
  simp only [wellFormed, ValidGraph, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Option.isSome_iff_exists]

/-- Completeness is about checking a supplied relation on well-formed
    graphs. It says nothing about how to find such a relation. -/
theorem graph_complete {a b : Graph} {r : Relation}
    (ha : wellFormed a = true) (hb : wellFormed b = true) (h : Strong a b r) :
    checkGraph a b r = true := by
  simp only [checkGraph, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨ha, hb⟩, h.entry⟩, ?_⟩
  rintro ⟨x,y⟩ rel
  obtain ⟨u, v, hu, hv, label, arity, next⟩ := h.step x y rel
  simp only [checkRow, hu, hv]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true label, edges_complete arity next⟩

/-- Compose certificates through one *identical* middle graph. -/
def compose (r s : Relation) : Relation :=
  r.flatMap fun (x,y) =>
    (s.filter fun p => p.1 == y).map fun p => (x,p.2)

theorem mem_compose {x z : Nat} {r s : Relation} :
    (x,z) ∈ compose r s ↔ ∃ y, (x,y) ∈ r ∧ (y,z) ∈ s := by
  simp only [compose, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩, hab, ⟨c,d⟩, ⟨hcd, eq⟩, he⟩
    simp only [beq_iff_eq] at eq
    cases he
    subst c
    exact ⟨b, hab, hcd⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨(x,y), hxy, (y,z), ⟨hyz, by simp⟩, rfl⟩

private theorem linked_compose {x y z : Option Nat} {r s : Relation}
    (h : Linked r x y) (k : Linked s y z) : Linked (compose r s) x z := by
  cases h with
  | none => cases k; exact .none
  | some rel =>
    cases k with
    | some rel' => exact .some (mem_compose.mpr ⟨_, rel, rel'⟩)

theorem Strong.trans {a b c : Graph} {r s : Relation}
    (h : Strong a b r) (k : Strong b c s) : Strong a c (compose r s) := by
  refine ⟨mem_compose.mpr ⟨0, h.entry, k.entry⟩, ?_⟩
  intro x z hxz
  obtain ⟨y, hxy, hyz⟩ := mem_compose.mp hxz
  obtain ⟨u, v, hu, hv, l, n, f⟩ := h.step x y hxy
  obtain ⟨v', w, hv', hw, l', n', g⟩ := k.step y z hyz
  have eq := Option.some.inj (hv.symm.trans hv')
  subst v'
  exact ⟨u, w, hu, hw, l.trans l', n.trans n', fun i => linked_compose (f i) (g i)⟩

theorem manifest {req : Request} (ok : check req = true) :
    req.changed ≠ [] ∧ req.changed.Nodup ∧
    req.graphs.map Prod.fst = req.changed ∧ req.witness.map Prod.fst = req.changed := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ne, nd⟩, gs⟩, ws⟩, _⟩ := ok
  exact ⟨by simpa using ne, nd, gs, ws⟩

theorem sound {req : Request} (ok : check req = true) {i : Nat} (hi : i ∈ req.changed) :
    i < req.count ∧ ∃ a b r, req.graphs.lookup i = some (a,b) ∧
      req.witness.lookup i = some r ∧ ValidGraph a ∧ ValidGraph b ∧ Strong a b r := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨bound, row⟩ := ok.2 i hi
  refine ⟨bound, ?_⟩
  unfold checkIndex at row
  split at row
  · rename_i a b r hg hw
    have strong := graph_sound row
    simp only [checkGraph, Bool.and_eq_true, shape] at row
    exact ⟨a, b, r, hg, hw, row.1.1.1, row.1.1.2, strong⟩
  · contradiction

/-- Follow an arbitrary list of successor indices, including invalid choices. -/
def observe (g : Graph) : List Nat → Option Nat → Option (Label × Nat)
  | _, none => none
  | [], some pc => (g.lookup pc).map fun n => (n.label, n.edges.length)
  | k :: ks, some pc => observe g ks ((g.lookup pc).bind fun n => n.edges[k]?)

theorem Strong.observations {a b : Graph} {r : Relation} (h : Strong a b r)
    (path : List Nat) : observe a path (some 0) = observe b path (some 0) := by
  suffices ∀ x y, Linked r x y → observe a path x = observe b path y from
    this _ _ (.some h.entry)
  induction path with
  | nil =>
    intro x y hxy
    cases hxy with
    | none => rfl
    | some rel =>
      obtain ⟨u, v, hu, hv, label, arity, _⟩ := h.step _ _ rel
      simp [observe, hu, hv, label, arity]
  | cons k ks ih =>
    intro x y hxy
    cases hxy with
    | none => rfl
    | some rel =>
      obtain ⟨u, v, hu, hv, _, _, next⟩ := h.step _ _ rel
      simp only [observe, hu, hv, Option.bind_some]
      exact ih _ _ (next k)

/-- A common deterministic interpreter can use the label and its entire state.
    It can stop (including an exception) or select an outgoing edge. It has
    no access to a graph's PC, layout, or discarded source information. -/
inductive Action (σ α : Type) where
  | stop (result : α)
  | take (index : Nat) (state : σ)

inductive Trace (σ α ε : Type) where
  | limit (state : σ)
  | stuck (state : σ)
  | stop (result : α)
  | emit (event : ε) (rest : Trace σ α ε)

variable {σ α ε : Type}

def run (g : Graph) (step : Label → σ → ε × Action σ α) :
    Nat → Option Nat → σ → Trace σ α ε
  | 0, _, s => .limit s
  | _ + 1, none, s => .stuck s
  | n + 1, some pc, s =>
    match g.lookup pc with
    | none => .stuck s
    | some u =>
      let (e, action) := step u.label s
      .emit e (match action with
        | .stop result => .stop result
        | .take k s' => run g step n u.edges[k]? s')

theorem Strong.runs {a b : Graph} {r : Relation} (h : Strong a b r)
    (step : Label → σ → ε × Action σ α) (fuel : Nat) (state : σ) :
    run a step fuel (some 0) state = run b step fuel (some 0) state := by
  suffices ∀ x y, Linked r x y → ∀ s, run a step fuel x s = run b step fuel y s from
    this _ _ (.some h.entry) state
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro x y hxy s
    cases hxy with
    | none => rfl
    | some rel =>
      obtain ⟨u, v, hu, hv, label, _, next⟩ := h.step _ _ rel
      simp only [run, hu, hv, label]
      cases step v.label s with
      | mk e action =>
        cases action with
        | stop => rfl
        | take k s' => exact congrArg (Trace.emit e) (ih _ _ (next k) s')

end Flow
