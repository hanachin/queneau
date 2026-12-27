import BodyImage

/-! MRI 4.1 records the number of static assignments in a two-bit
    field per local. Sharing a Proc can observe that field via
    env_copy. Keep the bytes in both images. A change needs separate
    authorization, exact store counts and a check of *both* capture
    tables across the whole file. -/
namespace Site.Exec.Reassignment
open Flow

def name := "closed-captures"

-- iseq_lvar_state_get in iseq.h, four entries to the byte. Missing
-- buffers (e.g. the rescue variable) never authorize a change.
def flag (b : Body) (j : Nat) : Option Nat :=
  b.frame.states.data[j / 4]?.map fun v => (v.toNat >>> ((j % 4) * 2)) % 4

def changes (x y : Body) : List Nat :=
  (List.range (4 * x.frame.states.size)).filter fun j => flag x j != flag y j

def stores (b : Body) (j : Nat) : Nat :=
  let idx := b.frame.locals.size + 2 - j
  (b.code.filter fun op => match op.label with
    | ⟨"setlocal_WC_0",_,[.word k]⟩ | ⟨"setlocal",_,[.word k,.word 0]⟩ => k == idx
    | _ => false).size

-- The initialized/reassigned marker must be reconstructible from
-- actual local assignment sites in each ISeq. No parameter, hidden
-- slot, outer store, undefined value or padding bit qualifies.
def counted (b : Body) (j : Nat) :=
  (b.frame.metadata[2]?).any (· ≤ j) &&
  (flag b j == some 1 && stores b j == 1 || flag b j == some 2 && 2 ≤ stores b j)

def allowed (args : List String) (x y : Body) :=
  decide (x.frame.states = y.frame.states) ||
    (args.contains name && x.frame.states.size == y.frame.states.size &&
    x.frame.states.size == (x.frame.locals.size + 3) / 4 && !(changes x y).isEmpty &&
    (changes x y).all fun j => j < x.frame.locals.size && counted x j && counted y j)

def captures (a : Image) : List Nat :=
  a.bodies.toList.flatMap fun b => b.frame.captures.toList.map Prod.fst

def known (a b : Image) := captures a ++ captures b

def dynamic (a : Image) := a.invokes "binding" || a.invokes "eval"

-- The pool and bodies are shared with the very same flow check.
-- Deliberately over-approximate: a capture of the same name in an
-- unrelated scope also prevents changing that local.
def row (args : List String) (a b : Image) (i : Nat) :=
  let x := atIndex a i
  let y := atIndex b i
  decide (x.frame.locals = y.frame.locals ∧ x.frame.captures = y.frame.captures) &&
    allowed args x y &&
    (decide (x.frame.states = y.frame.states) ||
      (!dynamic a && !dynamic b && (changes x y).all fun j =>
        x.frame.locals[j]?.any fun id => !((known a b).contains id) &&
          a.pool[id]?.any (·.tag == 84)))

def screen (args : List String) (a b : Image) :=
  (List.range a.bodies.size).all (row args a b)

variable {args : List String} {a b : Image} {x y : Body} {i j id : Nat}

theorem reconstructed (ok : counted x j) :
    (∃ n, x.frame.metadata[2]? = some n ∧ n ≤ j) ∧
      ((flag x j = some 1 ∧ stores x j = 1) ∨ (flag x j = some 2 ∧ 2 ≤ stores x j)) := by
  simpa only [counted,Bool.and_eq_true,Bool.or_eq_true,Option.any_eq_true,beq_iff_eq,
    decide_eq_true_eq] using ok

theorem justified (ok : allowed args x y) (diff : x.frame.states ≠ y.frame.states) :
    name ∈ args ∧ x.frame.states.size = y.frame.states.size ∧
    x.frame.states.size = (x.frame.locals.size + 3) / 4 ∧
    changes x y ≠ [] ∧ ∀ k ∈ changes x y, k < x.frame.locals.size ∧ counted x k ∧ counted y k := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,diff,false_or,
    List.contains_iff_mem,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,fun k mem =>
    ⟨(ok.2 k mem).1.1,(ok.2 k mem).1.2,(ok.2 k mem).2⟩⟩

private theorem different (ok : allowed args x y) (h : j < x.frame.locals.size)
    (diff : flag x j ≠ flag y j) : j ∈ changes x y := by
  have neq : x.frame.states ≠ y.frame.states := fun eq => diff (by simp [flag,eq])
  have size := (justified ok neq).2.2.1
  simp [changes,diff]
  omega

-- A lookup can fail to find a name in this frame. When it succeeds
-- keep the slot and its entire assignment state, even if only the
-- test for reassignment affects MRI's isolation error.
def lookup (x : Body) (id j : Nat) : Option (Option Nat) :=
  if x.frame.locals[j]? = some id then some (flag x j) else none

theorem visible (ok : screen args a b) (lt : i < a.bodies.size)
    (seen : id ∈ known a b) (j : Nat) :
    lookup (atIndex a i) id j = lookup (atIndex b i) id j := by
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,Option.any_eq_true,Bool.not_eq_true'] at h
  unfold lookup
  rw [← h.1.1.1]
  split
  · rename_i idx
    have lt' := (Array.getElem?_eq_some_iff.mp idx).choose
    have eq : flag (atIndex a i) j = flag (atIndex b i) j := by
      apply Classical.byContradiction
      intro neq
      have change := different h.1.2 lt' neq
      rcases h.2 with same | absent
      · exact neq (by simp [flag,same])
      obtain ⟨key,eq,no,_⟩ := absent.2 j change
      rw [idx] at eq
      cases eq
      simp [seen] at no
    rw [eq]
  · rfl

-- An arbitrary traversal of nested environments in arbitrary order.
-- Both non-matches and the first match (which can raise) agree, so
-- subsequent lookup choices can depend on all earlier answers.
abbrev Query := Nat × Nat × Nat

def answers (a : Image) (queries : List Query) :=
  queries.map fun (i,id,j) => lookup (atIndex a i) id j

theorem observed (ok : screen args a b) (queries : List Query)
    (closed : ∀ q ∈ queries, q.1 < a.bodies.size ∧ q.2.1 ∈ known a b) :
    answers a queries = answers b queries := by
  apply List.map_congr_left
  rintro ⟨i,id,j⟩ mem
  exact visible ok (closed _ mem).1 (closed _ mem).2 j

-- Quantifying over arbitrary consumers of the lookup function also
-- covers adaptive reads, such as stopping on the first matching ID or
-- raising immediately on a reassigned local in an enclosing frame.
abbrev StaticQuery (a b : Image) :=
  {q : Query // q.1 < a.bodies.size ∧ q.2.1 ∈ known a b}

def consult (x : Image) (q : StaticQuery a b) :=
  lookup (atIndex x q.val.1) q.val.2.1 q.val.2.2

theorem adaptive {α : Sort u} (ok : screen args a b)
    (use : (StaticQuery a b → Option (Option Nat)) → α) :
    use (consult a) = use (consult b) := by
  apply congrArg use
  funext q
  exact visible ok q.property.1 q.property.2 q.val.2.2

theorem required (ok : screen args a b) (lt : i < a.bodies.size)
    (diff : (atIndex a i).frame.states ≠ (atIndex b i).frame.states) :
    name ∈ args ∧ dynamic a = false ∧ dynamic b = false ∧
    ∀ k ∈ changes (atIndex a i) (atIndex b i),
      counted (atIndex a i) k ∧ counted (atIndex b i) k ∧
      ∃ key, (atIndex a i).frame.locals[k]? = some key ∧ key ∉ known a b := by
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,diff,false_or,
    List.all_eq_true,Option.any_eq_true,Bool.not_eq_true'] at h
  have auth := justified h.1.2 diff
  refine ⟨auth.1,h.2.1.1,h.2.1.2,?_⟩
  intro k mem
  obtain ⟨key,eq,no,_⟩ := h.2.2 k mem
  have pair := (auth.2.2.2.2 k mem).2
  exact ⟨pair.1,pair.2,key,eq,by simpa using no⟩

end Site.Exec.Reassignment
