import NumberEvidence
import BranchEntry

/-! Reuse the existing complete image checker for proposal search. Its
    internal names are not permissions. Recheck every law against the
    original policy or a fresh two-sided receipt. The additional route
    cannot use poll projection, even in a mixed comparison. -/
namespace Site.Exec.Stack.NumberAdmission
open Flow Flow.Machine Origin

def enabled (m : Nat) (args : List String) :=
  (m == 128 || m == 4096) && args.contains "numeric-predicates" &&
    args.any (fun s => (NumberScope.parse s).isSome)

-- Used only to enumerate and validate candidate instruction templates.
-- Do not send the hints back as grants or enter them in the IBF cache.
def search (args : List String) : List String :=
  args ++ ((args.filterMap NumberScope.parse).map (fun k => "number:" ++ k.name)).eraseDups

def ordinary (args : List String) (a : Image) (i : Nat) (t : Point) :=
  match t.part with
  | .law _ r .. => authorized args a.pool (atIndex a i) r
  | _ => true

def covered (args : List String) (a b : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun i =>
    (maps i).all fun t =>
      ordinary args a i t || (NumberEvidence.identify args a b i t).isSome

def accept (m : Nat) (args : List String) (a b : Image) :=
  let hints := search args
  let maps := plans m hints a b
  enabled m args && check m hints a b &&
    Compatibility.approved hints a maps && covered args a b maps

def evaluate (m : Nat) (args : List String) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if accept m args a b then
    return some ((a.bodies.zip b.bodies).filter (fun (x,y) => decide (x ≠ y))).size
  return none

def verify (m : Nat) (args : List String) (left right : IBF.Input) :=
  evaluate m args (readPair args left right)

def dispatch (m : Nat) (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let ordinary := Elision.dispatch m args prior left right
  if enabled m args then
    match ordinary.1 with
    | .ok none =>
      let (inputs,next) := Batch.inputs args ordinary.2 left right
      (evaluate m args inputs,some next)
    | _ => ordinary
  else ordinary

variable {m n i : Nat} {args : List String} {a b : Image} {t : Point}
  {left right : IBF.Input} {prior : Option Batch.Saved}
  {H : Type} {host : Host H} {initial : Process H}

theorem dispatch_sound (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    (Elision.dispatch m args prior left right).1 = .ok (some n) ∨
      verify m args left right = .ok (some n) := by
  unfold dispatch at ok
  dsimp only at ok
  split at ok
  · split at ok
    · right
      simpa only [Batch.inputs_eq,verify] using ok
    · exact .inl ok
  · exact .inl ok

theorem decoded (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b := by
  cases h : readPair args left right <;>
    simp [verify,evaluate,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · exact ⟨a,b,rfl,by assumption⟩
  · cases ok

theorem linked (ok : accept m args a b) :
    LinkedImage m (search args) a b (plans m (search args) a b) := by
  have pass := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).2
  obtain ⟨h,rows⟩ := checked pass
  exact linked_certificates (evidence h) rows

-- No term may apply at another point just because proposal search
-- found another syntactically admissible read of the same name.
theorem required (ok : accept m args a b) (mem : t ∈ plans m (search args) a b i)
    (other : ordinary args a i t = false) :
    ∃ q, NumberEvidence.identify args a b i t = some q ∧
      NumberEvidence.Valid args a b i t q := by
  have bound : i < a.bodies.size := by
    apply Classical.byContradiction
    intro miss
    have miss' : b.bodies.size ≤ i := (linked ok).size ▸ Nat.le_of_not_lt miss
    simp [plans,atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt miss),
      Array.getElem?_eq_none miss',selected] at mem
  have all := (Bool.and_eq_true_iff.mp ok).2
  have found := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr bound)) t mem
  simp only [other,Bool.false_or,Option.isSome_iff_exists] at found
  obtain ⟨q,h⟩ := found
  exact ⟨q,h,NumberEvidence.checked h⟩

-- All previously authorized sites still owe their full runtime law.
-- At a new site it suffices to supply the indicated argument and the
-- ordinary numeric protocol, never the equivalence of the two snippets.
def Inputs (args : List String) (a b : Image) (maps : Maps) (host : Host H)
    (initial : Process H) :=
  ∀ i, ∀ t ∈ maps i,
    if ordinary args a i t then
      ∀ s, At a host initial i t.x s → ∀ log,
        Need (search args) a.pool (host.vm i) s log t.part ∧
        localOnly (host.router.allow a.pool i) t.part
    else ∀ q, NumberEvidence.identify args a b i t = some q →
      host.router.allow a.pool i = (fun _ => true) ∧ NumberEvidence.Supplies a host initial i q

theorem conditions (ok : accept m args a b) (start : Started a initial)
    (facts : Inputs args a b (plans m (search args) a b) host initial) :
    Conditions (search args) a (plans m (search args) a b) host initial := by
  intro n i rest pc s log reached t mem eq
  subst pc
  have seen : At a host initial i t.x s := ⟨n,rest,log,reached⟩
  have h := facts i t mem
  split at h
  · exact h s seen log
  · rename_i miss
    obtain ⟨q,found,ready⟩ := required ok mem (Bool.eq_false_iff.mpr miss)
    obtain ⟨routing,supplied⟩ := h q found
    exact ⟨NumberEvidence.sound ready start seen routing supplied _ log,
      by rw [routing]; exact unrestricted _⟩

theorem binary (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a b (plans m (search args) a b) host (start i x s) →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,h,pass⟩ := decoded ok
  have link := linked pass
  refine ⟨a,b,h,pass,?_⟩
  intro H host i x y s entry facts
  have startOK : Started a (start i x s) := by
    refine ⟨i,x,s,rfl,?_⟩
    rcases entry with ⟨rfl,rfl⟩ | mem
    · simp [Origin.entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  apply agreement link _ (conditions pass startOK facts)
  refine ⟨.nil,.pc ?_⟩
  rcases entry with ⟨rfl,rfl⟩ | option
  · exact (link.bodies i).entry
  · exact (link.bodies i).optional.2 _ option

end Site.Exec.Stack.NumberAdmission
