import BodyRequirements
import JumpDecision

/-! A proof conditional on false is easy to obtain and useless to a
    caller. Check necessary conditions of the inferred contracts against
    the literal definitions of the actual inputs. A successful screen
    does not assert that the user-supplied assumptions hold. -/
namespace Site.Exec.Stack.Compatibility
open Flow Flow.Machine Context

variable {H : Type} {a : Image} {host : Host H} {s : State H} {x i n : Nat}
  {P : Value → Prop} {allows : Value → Bool}

def source (allows : Value → Bool) (filtered : Bool) (p : Binding.Provider) :=
  p.exact.all fun v => (filtered && !v.truth) || allows v

def stores (allows : Value → Bool) (filtered : Bool) (xs : List (Nat × Binding.Provider)) :=
  xs.all fun e => source allows filtered e.2

theorem stores_ok {xs : List (Nat × Binding.Provider)} {filtered : Bool}
    (spec : ∀ v, P v → allows v)
    (given : ∀ item ∈ xs, Binding.Provides a host s i (Binding.Filter P filtered) item.2) :
    stores allows filtered xs := by
  apply List.all_eq_true.mpr
  rintro ⟨pc,p⟩ mem
  have h := given _ mem
  change source allows filtered p
  unfold source
  cases picked : p.exact
  · rfl
  rename_i v
  simp only [Option.all]
  have h := Binding.provides_exact h picked
  change Binding.Filter P filtered v at h
  cases filtered
  · exact spec v h
  · cases hv : v.truth
    · simp
    · simpa using spec v (h hv)

def request (allows : Value → Bool) : Lineage.Request → Bool
  | .output _ g p => p.exact.all fun v => !g.includes v || allows v
  | _ => true

def binding (allows : Value → Bool) : Binding.Requirement → Bool
  | .argument .. => true
  | .flow rs => rs.all (request allows)
  | .stored filtered xs _ | .joined _ _ filtered xs => stores allows filtered xs

theorem binding_ok {r : Binding.Requirement} (spec : ∀ v, P v → allows v)
    (given : Binding.Holds a host s x i n P r) : binding allows r := by
  cases r with
  | argument => rfl
  | stored => exact stores_ok spec given.2.1
  | joined => exact stores_ok spec given.2.2
  | flow rs =>
    apply List.all_eq_true.mpr
    intro r mem
    have data := given _ mem
    cases r with
    | output pc g src =>
      simp only [request]
      cases picked : src.exact
      · rfl
      rename_i v
      simp only [Option.all]
      have selected := Binding.provides_exact data picked
      cases hit : g.includes v
      · simp
      · simpa using spec v (selected hit)
    | _ => rfl

def input (allows : Value → Bool) : Context.Input → Bool
  | .slot _ r => binding allows r
  | .operation _ => true

theorem input_ok {r : Context.Input} (spec : ∀ v, P v → allows v)
    (given : r.Holds a host s x i P) : input allows r := by
  cases r with
  | slot => exact binding_ok spec given
  | operation => rfl

def variableInput (allows : Value → Bool) : Binding.Variable → Bool
  | .direct r => binding allows r
  | .mixed r => stores allows r.refined r.sources

theorem variable_ok {r : Binding.Variable} (spec : ∀ v, P v → allows v)
    (given : r.Holds a host s x i n P) : variableInput allows r := by
  cases r with
  | direct => exact binding_ok spec given
  | mixed => exact stores_ok spec given.2.2.1

structure Screen {α : Type} (f : Scheme α) where
  accepts : α → Bool
  necessary : ∀ {H : Type} {args a} {host : Host H} {s x i r},
    f.requires args a host s x i r → accepts r

def number : Value → Bool
  | .integer _ | .ref _ => true
  | _ => false

def numbers : Screen Context.numbers where
  accepts r := input number r.value
  necessary := by
    intro H args a host s x i r h
    obtain ⟨d,_,typed⟩ := h
    exact input_ok (fun v => by cases v <;> simp [number,Source.IsNumber]) typed

def integral : Value → Bool
  | .integer _ => true
  | _ => false

def integers : Screen Context.integers where
  accepts xs := xs.all (fun r => input integral r.value)
  necessary := by
    intro H args a host s x i xs h
    apply List.all_eq_true.mpr
    intro r mem
    exact input_ok (fun v => by cases v <;> simp [integral,Integers.integer]) (h.2.2 r mem).2.2

def result (q : Reads.Change) (v : Value) : Bool :=
  let need := (Replay.contextPost q).info
  (!need.nonNil || decide (v ≠ .nil)) && (!need.nonFalse || decide (v ≠ .bool false))

def reads : Screen Context.reads where
  accepts
    | .again _ | .decision _ | .operation _ | .hoist _ | .hoistSlot .. | .hoistFrame .. => true
    | .variable q _ src | .decisionSlot _ q _ src => variableInput (result q) src
  necessary := by
    intro H args a host s x i r h
    cases r with
    | again | decision | operation | hoist | hoistSlot | hoistFrame => rfl
    | «variable» q n src | decisionSlot _ q n src =>
      apply variable_ok _ h.2
      intro v data
      simp only [result,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
      constructor
      · cases e : (Replay.contextPost q).info.nonNil
        · exact .inl rfl
        · exact .inr (data.1 e)
      · cases e : (Replay.contextPost q).info.nonFalse
        · exact .inl rfl
        · exact .inr (data.2 e)

variable {α : Type} {f : Scheme α}

-- With no entry analysis the original site premise still applies.
-- Only an explicit contradiction rules out this proposal here.
def Screen.test (d : Screen f) (args : List String) (a : Image) (i : Nat) (t : Point) :=
  (f.inspect args a i i t.x t.part).all d.accepts

theorem Screen.contradiction (d : Screen f) {args : List String} {t : Point}
    (fail : d.test args a i t = false) :
    ∃ r, f.inspect args a i i t.x t.part = some r ∧
      ∀ {H : Type} (host : Host H) s x, ¬ f.requires args a host s x i r := by
  unfold test at fail
  cases e : f.inspect args a i i t.x t.part with
  | none => simp [e] at fail
  | some r =>
    refine ⟨r,rfl,?_⟩
    intro H host s x given
    simp [e,d.necessary given] at fail

def point (args : List String) (a : Image) (i : Nat) (t : Point) :=
  match t.part with
  | .law _ (.number ..) .. | .law _ (.reversed ..) .. => numbers.test args a i t
  | .law _ (.exchange ..) .. => integers.test args a i t
  | .read .. | .decision .. => reads.test args a i t
  | _ => true

def Infeasible (f : Scheme α) (args : List String) (a : Image) (i : Nat) (t : Point) :=
  ∃ r, f.inspect args a i i t.x t.part = some r ∧
    ∀ {H : Type} (host : Host H) s x, ¬ f.requires args a host s x i r

def Impossible (args : List String) (a : Image) (i : Nat) (t : Point) :=
  Infeasible Context.numbers args a i t ∨ Infeasible Context.integers args a i t ∨
    Infeasible Context.reads args a i t

variable {args : List String} {t : Point}

theorem impossible (fail : point args a i t = false) : Impossible args a i t := by
  unfold point at fail
  split at fail <;> first | contradiction | exact .inl (numbers.contradiction fail) |
    exact .inr (.inl (integers.contradiction fail)) | exact .inr (.inr (reads.contradiction fail))

def compatible (args : List String) (a : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun j => (maps j).all (point args a j)

theorem conflict {maps : Maps} (fail : compatible args a maps = false) :
    ∃ i, i < a.bodies.size ∧ ∃ t ∈ maps i, Impossible args a i t := by
  have bad := Bool.eq_false_iff.mp fail
  apply Classical.byContradiction
  intro miss
  apply bad
  simp only [compatible,List.all_eq_true,List.mem_range]
  intro j lt u mem
  cases e : point args a j u
  · exact False.elim (miss ⟨j,lt,u,mem,impossible e⟩)
  · rfl

-- A qualified result declaration must be tied to the receiver in
-- the original IBF. Never fall back to a premise at an arbitrary call
-- when an argument path or a second incoming edge cannot be explained.
def supplied (a : Image) (i : Nat) (p : Point) : Bool :=
  match p.part with
  | .identity c .. => (Delivery.inspect a i i p.x c).isSome
  | _ => true

def approved (args : List String) (a : Image) (maps : Maps) :=
  compatible args a maps &&
    (List.range a.bodies.size).all fun j => (maps j).all (supplied a j)

theorem named {maps : Maps} (ok : approved args a maps) (bound : i < a.bodies.size)
    (mem : t ∈ maps i) {c : Identity.Change} {u v : Nat}
    (kind : t.part = .identity c u v) :
    ∃ d, Context.identities.inspect args a i i t.x t.part = some d := by
  have ready := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr bound)) t mem
  simp only [supplied,kind,Option.isSome_iff_exists] at ready
  rw [kind]
  exact ready

def route (m : Nat) (args : List String) (jump : Bool) (a b : Image) :=
  if jump then Jumps.maps m args a b else plans m args a b

def filter (m : Nat) (args : List String) (jump : Bool)
    (input : Except String (Option (Image × Image))) (count : Nat) :
    Except String (Option Nat) := do
  let some (a,b) ← input | return none
  if approved args a (route m args jump a b) then return some count
  return none

def dispatch (m : Nat) (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let (answer,next,jump) := Jumps.dispatch m args prior left right
  match answer with
  | .ok (some n) =>
    let (input,saved) := Batch.inputs args next left right
    (filter m args jump input n,some saved)
  | _ => (answer,next)

variable {left right : IBF.Input} {m count n : Nat}

private theorem screened {jump : Bool}
    (ok : filter m args jump (readPair args left right) count = .ok (some n)) :
    count = n ∧ ∃ a b, readPair args left right = .ok (some (a,b)) ∧
      approved args a (route m args jump a b) := by
  cases hl : readPair args left right <;>
    simp [filter,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · cases ok
    exact ⟨rfl,a,b,rfl,by assumption⟩
  · simp at ok

theorem dispatch_sound {prior : Option Batch.Saved}
    (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧
      ((Exec.verify m args left right = .ok (some n) ∧ approved args a (plans m args a b)) ∨
       (Jumps.verify m args left right = .ok (some n) ∧ approved args a (Jumps.maps m args a b))) := by
  unfold dispatch at ok
  generalize e : Jumps.dispatch m args prior left right = result at ok
  obtain ⟨answer,next,jump⟩ := result
  cases answer with
  | error => contradiction
  | ok val =>
    cases val with
    | none => simp at ok
    | some count =>
      have raw := Jumps.dispatch_sound
        (show (Jumps.dispatch m args prior left right).1 = .ok (some count) by rw [e])
      rw [e] at raw
      simp only [Batch.inputs_eq] at ok
      obtain ⟨rfl,a,b,h,c⟩ := screened ok
      refine ⟨a,b,h,?_⟩
      cases jump
      · exact .inl ⟨raw,c⟩
      · exact .inr ⟨raw,c⟩

end Site.Exec.Stack.Compatibility
