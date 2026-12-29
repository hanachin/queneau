import FrameEntry

/-! Assigned numeric inputs in a file that also contains a local move.
    Scope inferred hints to the very same read and assignment in both
    images. Discharge every dynamic use by the existing stack proof via
    the proved process equality. The IBF cache uses the original terms. -/
namespace Site.Exec.Frames.Mixed
open Flow Flow.Machine Stack

variable {args : List String} {a b : Image} {n i : Nat} {left right : IBF.Input}

namespace Numbers

def accept (args : List String) (a b : Image) :=
  args.contains "numeric-predicates" && candidate a b && plainImage a &&
    (let terms := NumberAdmission.search args a b
     terms != args && Mixed.accept terms a b &&
       NumberAdmission.covered args a b (obligations (maps terms a b)))

structure Checked (args : List String) (a b : Image) : Prop where
  frame : Mixed.Checked (NumberAdmission.search args a b) a b
  simple : plainImage a
  justified : NumberAdmission.Justified args a b (obligations (maps (NumberAdmission.search args a b) a b))

theorem checked (ok : accept args a b) : Checked args a b := by
  simp only [accept,Bool.and_eq_true] at ok
  have ev := Mixed.checked ok.2.1.2
  refine ⟨ev,ok.1.2,NumberAdmission.justified ok.2.2 ?_⟩
  intro j t mem
  apply Classical.byContradiction
  intro miss
  have hj : b.bodies.size ≤ j := ev.linked.size ▸ Nat.le_of_not_lt miss
  have eq : atIndex a j = atIndex b j := by
    simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt miss),Array.getElem?_eq_none hj]
  simp [obligations,maps,choose,eq] at mem
  exact List.not_mem_nil mem.1

theorem receipt (ev : Checked args a b) {t : Point}
    (mem : t ∈ maps (NumberAdmission.search args a b) a b i) (other : NumberAdmission.ordinary args a i t = false) :
    ∃ q, NumberEvidence.identify args a b i t = some q ∧
      NumberEvidence.Valid args a b i t q := by
  apply ev.justified _ other
  apply List.mem_filter.mpr
  refine ⟨mem,?_⟩
  cases kind : t.part <;> simp [NumberAdmission.ordinary,kind,needsContract] at other ⊢

def verify (args : List String) (left right : IBF.Input) :=
  decidePair (accept args) (readPair args left right)

theorem binary (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ n = count a b ∧ Checked args a b ∧
      ∀ {H : Type} (u : Engine H) (i j k : Nat) (s : State H),
        ((j = 0 ∧ k = 0) ∨ (j,k) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        NumberAdmission.Inputs args a b (obligations (maps (NumberAdmission.search args a b) a b))
          (stackHost u) (start i j s) →
        Trace.Agreement a b u (maps (NumberAdmission.search args a b) a b) (Frames.entry i j s) (Frames.entry i k s) := by
  obtain ⟨a,b,h,pass,length⟩ := decoded ok
  have ev := checked pass
  refine ⟨a,b,h,length,ev,?_⟩
  intro H u i j k s first facts
  have init : Origin.Started a (start i j s) := by
    refine ⟨i,j,s,rfl,?_⟩
    rcases first with ⟨rfl,rfl⟩ | mem
    · simp [Origin.entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  refine agreement ev.frame ⟨⟨.nil,.pc ?_⟩,rfl⟩ ?_
  · rcases first with ⟨rfl,rfl⟩ | opt
    · exact (ev.frame.linked.bodies i).entry
    · exact (ev.frame.linked.bodies i).optional.2 _ opt
  · exact (conditions_iff ev.simple).mpr
      (NumberAdmission.conditions_of_justified ev.justified init facts)

theorem file {α} (f : Context.Scheme α) (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ Checked args a b ∧
      Inventory f (NumberAdmission.search args a b) a b := by
  obtain ⟨a,b,h,pass,_⟩ := decoded ok
  have ev := checked pass
  exact ⟨a,b,h,ev,inventory f ev.frame ev.simple⟩

end Numbers

-- Always try the existing stack proof and the literal declarations
-- first. Reuse the decode, never a prior map, claim, or result.
def dispatch (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let (inputs,next) := Batch.inputs args prior left right
  let result := match Composed.evaluate args inputs with
    | .ok none =>
      match decidePair (accept args) inputs with
      | .ok none => decidePair (Numbers.accept args) inputs
      | result => result
    | result => result
  (result,some next)

theorem dispatch_checked {prior : Option Batch.Saved}
    (ok : (dispatch args prior left right).1 = .ok (some n)) :
    Composed.verify args left right = .ok (some n) ∨
    verify args left right = .ok (some n) ∨ Numbers.verify args left right = .ok (some n) := by
  simp only [dispatch,Batch.inputs_eq] at ok
  unfold Composed.verify verify Numbers.verify
  split at ok
  · split at ok
    · exact .inr (.inr ok)
    · exact .inr (.inl ok)
  · exact .inl ok

end Site.Exec.Frames.Mixed
