import GuardFlow

/-! Additional, opt-in comparison of normalized MRI binaries. The strict
    checker retains its original contract, including exact frame equality. -/
namespace Flow.GuardIBF
open Machine GuardFlow
open IBF (Body)

def depth := 256
def work := 4096

-- Removing a single temporary dup can reduce the high-water mark by one.
-- Check the actual frame, changing only stack_max (metadata index 19).
def frames (a b : IBF.Frame) : Bool :=
  if a = b then true else
  match a.metadata[19]?, b.metadata[19]? with
  | some i, some j =>
    i > 0 && j > 0 && (i+1 == j || j+1 == i) &&
      decide ({a with metadata := a.metadata.setIfInBounds 19 j} = b)
  | _, _ => false

-- Preserve operands at suspension only for the separately selected law.
def guardedWith (keep : Bool) (p : Pool) (a b : Body) : Bool :=
  Images.supported a && Images.supported b && frames a.frame b.frame &&
    match Linear.graph a, Linear.graph b with
    | some g, some h =>
      wellFormed g && wellFormed h && (GuardFlow.inspect keep p g h depth work {} 0 0 none).isSome
    | _, _ => false

abbrev guarded := guardedWith false

def rows (keep : Bool) (p : Pool) : List Body → List Body → Nat → Option Nat
  | [], [], n => some n
  | a :: as, b :: bs, n =>
    if a = b then rows keep p as bs n
    else if Images.flow a b || guardedWith keep p a b then rows keep p as bs (n+1)
    else none
  | _, _, _ => none

def verifyWith (keep : Bool) (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.parse {} left
  let b ← IBF.parse {} right
  if a.pool = b.pool then return rows keep a.pool.literals a.records b.records 0
  return none

abbrev verify := verifyWith false

variable {keep : Bool}

-- Every accepted pair of changed programs has either the original
-- instruction-by-instruction guarantee or a complete projected trace.
def Agreement (keep : Bool) (p : Pool) (a b : Body) : Prop :=
  a = b ∨ (frames a.frame b.frame = true ∧ Images.supported a = true ∧
    Images.supported b = true ∧ ∃ xs ys, Linear.Program a xs ∧ Linear.Program b ys ∧
      ∀ {H : Type} (rt : Runtime H), Facts.Environment keep p rt → ∀ (s : State H) n,
        2*depth < n →
        project (Linear.execute xs (step p rt) n (some 0) s) =
        project (Linear.execute ys (step p rt) n (some 0) s))

theorem guarded_sound {p : Pool} {a b : Body} (ok : guardedWith keep p a b = true) :
    Agreement keep p a b := by
  simp only [guardedWith, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨sa,sb⟩,frame⟩,ok⟩ := ok
  split at ok
  · rename_i g h hg hh
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ok
    obtain ⟨⟨vg,vh⟩, result, _⟩ := ok
    obtain ⟨xs,px,lg⟩ := Linear.program hg (shape.mp vg)
    obtain ⟨ys,py,lh⟩ := Linear.program hh (shape.mp vh)
    refine .inr ⟨frame,sa,sb,xs,ys,px,py,?_⟩
    intro H rt alloc s n enough
    rw [Linear.simulation lg, Linear.simulation lh]
    exact result.property rt alloc s (Facts.empty s) n n enough enough
  · contradiction

theorem changed {p : Pool} {a b : Body} (ok : (Images.flow a b || guardedWith keep p a b) = true) :
    Agreement keep p a b := by
  rcases Bool.or_eq_true_iff.mp ok with strong | additional
  · cases Images.flow_sound (allow := true) (by simpa using strong : (true && Images.flow a b) = true) with
    | exact => exact .inl rfl
    | changed _ sa frame hg hh vg vh sim =>
      have sb := sa
      unfold Images.supported at sb
      rw [frame] at sb
      obtain ⟨_,px',lg⟩ := Linear.program hg vg
      obtain ⟨_,py',lh⟩ := Linear.program hh vh
      refine .inr ⟨by simp [frames,frame],sa,sb,_,_,px',py',?_⟩
      intro H rt _ s n _
      rw [Linear.simulation lg, Linear.simulation lh, sim.runs]
  · exact guarded_sound additional

theorem rows_sound {p : Pool} {as bs : List Body} {start count : Nat}
    (ok : rows keep p as bs start = some count) :
    start ≤ count ∧ (count = 0 → as = bs) ∧ as.length = bs.length ∧
    ∀ i : Nat, Option.Rel (Agreement keep p) as[i]? bs[i]? := by
  induction as generalizing bs start with
  | nil =>
    cases bs <;> simp [rows] at ok
    subst count
    exact ⟨by omega, fun _ => rfl, rfl, fun _ => by simp⟩
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [rows] at ok
      split at ok
      · rename_i eq
        obtain ⟨le,z,len,next⟩ := ih ok
        refine ⟨le,fun h => by rw [eq,z h],by simp [len],?_⟩
        intro i
        cases i with
        | zero => exact .some (.inl eq)
        | succ i => exact next i
      split at ok
      · rename_i yes
        obtain ⟨le,_,len,next⟩ := ih ok
        refine ⟨by omega, by omega, by simp [len],?_⟩
        intro i
        cases i with
        | zero => exact .some (changed yes)
        | succ i => exact next i
      · contradiction

theorem binary {left right : IBF.Input} {count : Nat} (ok : verifyWith keep left right = .ok (some count)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ (count = 0 → a.records = b.records) ∧
      a.records.length = b.records.length ∧
      ∀ i : Nat, Option.Rel (Agreement keep a.literals) a.records[i]? b.records[i]? := by
  cases hl : IBF.parse {} left <;> cases hr : IBF.parse {} right <;>
    simp [verifyWith, hl, hr, bind, Except.bind, pure, Except.pure] at ok
  rename_i a b
  obtain ⟨x, _, _, nx, encx, _⟩ := IBF.parse_spec hl
  obtain ⟨y, _, _, ny, ency, _⟩ := IBF.parse_spec hr
  subst a b
  split at ok
  · rename_i same
    exact ⟨x,y,IBF.roundtrip.mp encx, IBF.roundtrip.mp ency,
      congrArg IBF.Tables.literals same, (rows_sound (Except.ok.inj ok)).2⟩
  · simp at ok


-- A corollary about actual calls on each execution, independent of how
-- many call sites the compiler placed in either body.
theorem binary_effects {left right : IBF.Input} {count : Nat}
    (ok : verifyWith keep left right = .ok (some count)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧
      ∀ (i : Nat) (x y : Body), a.records[i]? = some x → b.records[i]? = some y → x ≠ y →
        ∃ xs ys, Linear.Program x xs ∧ Linear.Program y ys ∧
        ∀ {H : Type} (rt : Runtime H), Facts.Environment keep a.literals rt → ∀ (s : State H) n,
          2*depth < n →
          effects (Linear.execute xs (step a.literals rt) n (some 0) s) =
          effects (Linear.execute ys (step b.literals rt) n (some 0) s) := by
  obtain ⟨a,b,hl,hr,pool,_,len,all⟩ := binary ok
  refine ⟨a,b,hl,hr,pool,len,?_⟩
  intro i x y hx hy diff
  have agree := all i
  rw [hx,hy] at agree
  cases agree with
  | some h =>
    obtain ⟨_,_,_,xs,ys,px,py,traces⟩ := h.resolve_left diff
    refine ⟨xs,ys,px,py,?_⟩
    intro H rt alloc s n enough
    rw [← pool]
    simpa only [effects_project] using congrArg effects (traces rt alloc s n enough)

-- A law by itself must not silently enable unrelated guard comparisons.
def preserved (args : List String) (left right : IBF.Input) : Except String (Option Nat) := do
  if !args.contains "preserved-stack" then return none
  if (← verify left right).isSome then return none
  verifyWith true left right

theorem preserved_checked {args left right count}
    (ok : preserved args left right = .ok (some count)) :
    "preserved-stack" ∈ args ∧ verify left right = .ok none ∧
    verifyWith true left right = .ok (some count) := by
  cases h : verify left right with
  | error => simp [preserved,h,bind,Except.bind,pure,Except.pure] at ok; split at ok <;> cases ok
  | ok answer =>
    cases answer <;> simp [preserved,h,bind,Except.bind,pure,Except.pure] at ok ⊢
    all_goals split at ok <;> first | contradiction | simp_all

end Flow.GuardIBF
