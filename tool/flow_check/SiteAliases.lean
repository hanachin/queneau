/-! Closing explicitly declared pairs under equality. The names are
    never merged in an instruction stream or literal pool. This key is
    used only to ask whether a lookup has a forced equality. -/
namespace Site.NamePairs

variable {α β : Type} [DecidableEq α]

private def apply (steps : List (α × α)) (z : α) :=
  steps.foldl (fun k xy => if k = xy.2 then xy.1 else k) z

-- Keep the computed endpoints as data. Re-evaluating a recursively
-- composed function at both endpoints can duplicate work exponentially.
private def prepare : List (α × α) → List (α × α)
  | [] => []
  | (x,y) :: tail =>
    let steps := prepare tail
    steps ++ [(apply steps x,apply steps y)]

def key (rules : List (α × α)) (x : α) := apply (prepare rules) x

private theorem merge (x y z : α) (rules : List (α × α)) :
    key ((x,y)::rules) z = if key rules z = key rules y then key rules x else key rules z := by
  simp [key,prepare,apply,List.foldl_append]

def Respects (rules : List (α × α)) (f : α → β) :=
  ∀ x y, (x,y) ∈ rules → f x = f y

variable {rules : List (α × α)} {x y : α}

theorem respects (rules : List (α × α)) : Respects rules (key rules) := by
  intro x y mem
  induction rules with
  | nil => contradiction
  | cons e more ih =>
    obtain ⟨a,b⟩ := e
    rcases List.mem_cons.mp mem with h | h
    · cases h
      simp [merge]
    · simp only [merge,ih h]

theorem preserves {f : α → β} (given : Respects rules f) (z : α) :
    f (key rules z) = f z := by
  induction rules generalizing z with
  | nil => rfl
  | cons e more ih =>
    obtain ⟨a,b⟩ := e
    have prev := ih (fun x y h => given x y (List.mem_cons_of_mem _ h))
    simp only [merge]
    split
    · rename_i eq
      exact (prev a).trans ((given a b (by simp)).trans ((prev b).symm.trans ((congrArg f eq.symm).trans (prev z))))
    · exact prev z

theorem forced {f : α → β} (given : Respects rules f) (eq : key rules x = key rules y) :
    f x = f y := (preserves given x).symm.trans ((congrArg f eq).trans (preserves given y))

inductive Connected (rules : List (α × α)) : α → α → Prop
  | same (x : α) : Connected rules x x
  | edge {x y} : (x,y) ∈ rules → Connected rules x y
  | symm {x y} : Connected rules x y → Connected rules y x
  | trans {x y z} : Connected rules x y → Connected rules y z → Connected rules x z

-- Search is complete and sound for exactly these undirected paths,
-- including chains, duplicate declarations and cycles.
theorem exact_iff : key rules x = key rules y ↔ Connected rules x y := by
  constructor
  · intro eq
    have valid : Respects rules (Connected rules x) := by
      intro a b edge
      exact propext ⟨fun h => h.trans (.edge edge),fun h => h.trans (.symm (.edge edge))⟩
    exact (forced valid eq).mp (.same _)
  · intro path
    induction path with
    | same => rfl
    | edge e => exact respects rules _ _ e
    | symm _ ih => exact ih.symm
    | trans _ _ first last => exact first.trans last

end Site.NamePairs
