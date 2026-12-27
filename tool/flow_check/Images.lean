import Indexed
import Roundtrip
import Linear

/-! Search for a relation on the two graphs decoded from normalized IBF.
    Search is untrusted. Check every result with the proved indexed checker. -/
namespace Flow.Images

open IBF (Body Image)

abbrev graph := Linear.graph

private def explore (a b : Indexed.Nodes) :
    Nat → Relation → Indexed.Pairs → Relation → Option Relation
  | _, [], _, result => some result
  | 0, _ :: _, _, _ => none
  | fuel+1, (x,y) :: rest, seen, result => do
    if seen.contains (x,y) then return ← explore a b fuel rest seen result
    let u ← a[x]?
    let v ← b[y]?
    guard (u.label = v.label && u.edges.length == v.edges.length)
    let more := u.edges.zip v.edges
    explore a b fuel (more ++ rest) (seen.insert (x,y)) ((x,y) :: result)

def search (a b : Graph) : Option Relation :=
  -- At most two edges per new pair. Repeated visits close cycles.
  explore (.ofList a) (.ofList b) (1 + 2*a.length*b.length) [(0,0)] ∅ []

-- Optional-argument dispatch and catch handlers have extra entry points.
-- Only the exact comparison is available in these cases.
def supported (b : Body) : Bool :=
  b.frame.optional.isEmpty && b.frame.handlers.isEmpty

def flow (a b : Body) : Bool :=
  supported a && decide (a.frame = b.frame) &&
    match graph a, graph b with
    | some g, some h =>
      match search g h with
      | some r => Indexed.check g h r
      | none => false
    | _, _ => false

def rows (allow : Bool) : List Body → List Body → Nat → Option Nat
  | [], [], n => some n
  | a :: as, b :: bs, n =>
    if a = b then rows allow as bs n
    else if allow && flow a b then rows allow as bs (n+1)
    else none
  | _, _, _ => none

def checkImages (allow : Bool) (a b : Image) : Option Nat :=
  if a.pool = b.pool then rows allow a.records b.records 0 else none

def verify (opts : IBF.Options) (allow : Bool) (left right : IBF.Input) :
    Except String (Option Nat) := do
  let a ← IBF.parse opts left
  let b ← IBF.parse opts right
  return checkImages allow a b

inductive Related (allow : Bool) : Body → Body → Prop where
  | exact (a : Body) : Related allow a a
  | changed {a b : Body} {g h : Graph} {r : Relation} :
      allow = true → supported a = true → a.frame = b.frame →
      graph a = some g → graph b = some h →
      ValidGraph g → ValidGraph h → Strong g h r → Related allow a b

theorem flow_sound {allow : Bool} {a b : Body} (ok : (allow && flow a b) = true) :
    Related allow a b := by
  simp only [flow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨yes, ⟨supp, frame⟩, ok⟩ := ok
  split at ok
  · rename_i g h hg hh
    split at ok
    · rw [Indexed.check_eq] at ok
      have valid := ok
      simp only [checkGraph, Bool.and_eq_true] at valid
      exact .changed yes supp frame hg hh (shape.mp valid.1.1.1)
        (shape.mp valid.1.1.2) (graph_sound ok)
    · contradiction
  · contradiction

theorem rows_sound {allow : Bool} {xs ys : List Body} {start count : Nat}
    (ok : rows allow xs ys start = some count) :
    start ≤ count ∧ (count = start ∨ allow = false → xs = ys) ∧
    xs.length = ys.length ∧ ∀ i : Nat, Option.Rel (Related allow) xs[i]? ys[i]? := by
  induction xs generalizing ys start with
  | nil =>
    cases ys <;> simp [rows] at ok
    exact ⟨by omega, fun _ => rfl, rfl, fun _ => by simp⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp [rows] at ok
    | cons b ys =>
      simp only [rows] at ok
      split at ok
      · rename_i eq
        obtain ⟨le, exactRows, len, next⟩ := ih ok
        refine ⟨le, fun h => by rw [eq, exactRows h], by simp [len], ?_⟩
        intro i
        cases i with
        | zero => rw [eq]; exact .some (.exact b)
        | succ i => exact next i
      · split at ok
        · rename_i h
          obtain ⟨le, _, len, next⟩ := ih ok
          refine ⟨by omega, ?_, by simp [len], ?_⟩
          · rintro (eq | no)
            · omega
            · simp [no] at h
          · intro i
            cases i with
            | zero => exact .some (flow_sound h)
            | succ i => exact next i
        · contradiction

def Agreement (allow : Bool) (count : Nat) (a b : Image) : Prop :=
  a.pool = b.pool ∧ (count = 0 ∨ allow = false → a.records = b.records) ∧
    a.records.length = b.records.length ∧
    ∀ i : Nat, Option.Rel (Related allow) a.records[i]? b.records[i]?

theorem images_sound {allow : Bool} {a b : Image} {count : Nat}
    (ok : checkImages allow a b = some count) : Agreement allow count a b := by
  unfold checkImages at ok
  split at ok
  · exact ⟨by assumption, (rows_sound ok).2⟩
  · contradiction

/-- The hypothesis is an actual decision on two byte arrays, including the
    source-hash checks. No graph, normalized value or witness is an input. -/
theorem binary_sound {opts : IBF.Options} {allow : Bool} {left right : IBF.Input} {n : Nat}
    (ok : verify opts allow left right = .ok (some n)) :
    ∃ a b, IBF.parse opts left = .ok a ∧ IBF.parse opts right = .ok b ∧ Agreement allow n a b := by
  cases hl : IBF.parse opts left <;> cases hr : IBF.parse opts right <;>
    simp [verify, hl, hr, bind, Except.bind, pure, Except.pure] at ok
  exact ⟨_, _, rfl, rfl, images_sound ok⟩

/-- These are the only policies the binary protocol permits. Keeping IDs
    or event bits requires exact equality, as in the ordinary CLI. -/
def decideIBF (flags : Nat) (left right : IBF.Input) : Except String (Option Nat) :=
  if flags ≤ 4 then
    verify ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩ (flags == 4) left right
  else .error "flags"

theorem exact_sound {flags : Nat} {left right : IBF.Input} {n : Nat}
    (strict : flags < 4 ∨ n = 0) (ok : decideIBF flags left right = .ok (some n)) :
    ∃ a, IBF.parse ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩ left = .ok a ∧
         IBF.parse ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩ right = .ok a := by
  have supported : flags ≤ 4 := by
    by_cases h : flags ≤ 4
    · exact h
    simp [decideIBF, h] at ok
  rw [decideIBF, if_pos supported] at ok
  obtain ⟨a, b, hl, hr, pool, same, _⟩ := binary_sound ok
  have eq := same (by
    rcases strict with h | h
    · exact .inr (by simp [show flags ≠ 4 from by omega])
    · exact .inl h)
  have identical : a = b := by
    cases a; cases b
    simp_all
  exact ⟨a, hl, identical.symm ▸ hr⟩

/-- No implicit omissions between the input bytes and exact equality.
    Either side's retained image plus the other side's allowed omissions
    reproduces that other side byte-for-byte. -/
theorem exact_preserves {flags : Nat} {x y : IBF.Input} {n : Nat}
    (strict : flags < 4 ∨ n = 0) (ok : decideIBF flags x y = .ok (some n)) :
    let opts : IBF.Options := ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩
    ∃ a b, IBF.read x = .ok a ∧ IBF.read y = .ok b ∧ IBF.Orders a ∧ IBF.Orders b ∧
      IBF.Agree opts a b ∧
      IBF.emit (IBF.restore (IBF.normalize opts a) (IBF.omitted opts b)) = .ok y ∧
      IBF.emit (IBF.restore (IBF.normalize opts b) (IBF.omitted opts a)) = .ok x := by
  obtain ⟨image, left, right⟩ := exact_sound strict ok
  obtain ⟨a, ha, oa, ea, _, ax⟩ := IBF.parse_spec left
  obtain ⟨b, hb, ob, eb, _, by'⟩ := IBF.parse_spec right
  exact ⟨a, b, ha, hb, oa, ob, (IBF.normalize_iff _ _ _).mp (ea.trans eb.symm),
    by rw [ea]; exact by', by rw [eb]; exact ax⟩

variable {σ α ε : Type}

def SameRuns (step : Label → σ → ε × Action σ α) (a b : Body) : Prop :=
  a.frame = b.frame ∧
  (a = b ∨ ∃ g h, graph a = some g ∧ graph b = some h ∧
    ∀ fuel state, run g step fuel (some 0) state = run h step fuel (some 0) state)

/-- A positive binary decision implies identical pools and frames. At each
    index either the full body agrees or every bounded execution agrees
    under a common label interpreter. No termination assumption is needed. -/
theorem binary_runs {flags : Nat} {left right : IBF.Input} {n : Nat}
    (ok : decideIBF flags left right = .ok (some n)) (step : Label → σ → ε × Action σ α) :
    ∃ a b, IBF.parse ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩ left = .ok a ∧
      IBF.parse ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩ right = .ok b ∧
      a.pool = b.pool ∧ a.records.length = b.records.length ∧
      ∀ i : Nat, Option.Rel (SameRuns step) a.records[i]? b.records[i]? := by
  unfold decideIBF at ok
  split at ok
  · obtain ⟨a, b, hl, hr, pool, _, len, rel⟩ := binary_sound ok
    refine ⟨a, b, hl, hr, pool, len, ?_⟩
    intro i
    generalize hx : a.records[i]? = x
    generalize hy : b.records[i]? = y
    have pair := rel i
    rw [hx, hy] at pair
    cases pair with
    | none => exact .none
    | some h =>
      apply Option.Rel.some
      cases h with
      | exact => exact ⟨rfl, .inl rfl⟩
      | changed _ _ frame hg hh _ _ strong =>
        exact ⟨frame, .inr ⟨_, _, hg, hh, strong.runs step⟩⟩
  · contradiction

/-- The same guarantee at the boundary of the CLI. Unchanged bodies
    can contain instructions outside the flow subset. Changed bodies
    have a complete linear decoding and no dangling control transfers. -/
def SameProgram (σ α ε : Type) (a b : Body) : Prop :=
  a.frame = b.frame ∧ (a = b ∨
    supported a = true ∧ supported b = true ∧
    ∃ xs ys, Linear.Program a xs ∧ Linear.Program b ys ∧
      ∀ (step : Label → σ → ε × Action σ α) fuel s,
        Linear.execute xs step fuel (some 0) s = Linear.execute ys step fuel (some 0) s)

theorem binary_programs (σ α ε : Type) {flags : Nat} {left right : IBF.Input} {n : Nat}
    (ok : decideIBF flags left right = .ok (some n)) :
    let opts : IBF.Options := ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      (IBF.normalize opts a).pool = (IBF.normalize opts b).pool ∧
      a.records.length = b.records.length ∧
      ∀ i : Nat, Option.Rel (SameProgram σ α ε) a.records[i]? b.records[i]? := by
  unfold decideIBF at ok
  split at ok
  · obtain ⟨a, b, hl, hr, pool, _, len, rel⟩ := binary_sound ok
    obtain ⟨x, _, _, eqx, encx, _⟩ := IBF.parse_spec hl
    obtain ⟨y, _, _, eqy, ency, _⟩ := IBF.parse_spec hr
    subst a b
    refine ⟨x, y, IBF.roundtrip.mp encx, IBF.roundtrip.mp ency, pool, len, ?_⟩
    intro i
    have pair : Option.Rel (Related (flags == 4)) x.records[i]? y.records[i]? := rel i
    generalize hx : x.records[i]? = u
    generalize hy : y.records[i]? = v
    rw [hx, hy] at pair
    cases pair with
    | none => exact .none
    | some h =>
      apply Option.Rel.some
      cases h with
      | exact => exact ⟨rfl, .inl rfl⟩
      | changed _ sup frame hg hh vg vh strong =>
        have other := sup
        unfold supported at other
        rw [frame] at other
        exact ⟨frame, .inr ⟨sup, other, Linear.direct hg hh vg vh strong⟩⟩
  · contradiction

end Flow.Images
