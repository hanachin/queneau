import Images
import Lean.Data.Json

/-! An exact mismatch is a statement about normalized images only.
    A changed record can still have equal behavior. No source strings or
    literal values are needed to show the first differing record. -/
namespace Flow.Differences
open Lean (Json toJson)
open IBF (Image Body)

def first : List Body → List Body → Option Nat
  | [], [] => none
  | x::xs, y::ys => if x = y then (first xs ys).map (· + 1) else some 0
  | _, _ => some 0

theorem earliest {xs ys : List Body} {n : Nat} (h : first xs ys = some n) :
    xs[n]? ≠ ys[n]? ∧ ∀ i < n, xs[i]? = ys[i]? := by
  induction xs generalizing ys n with
  | nil =>
    cases ys with
    | nil => simp [first] at h
    | cons => simp [first] at h; subst n; simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [first] at h; subst n; simp
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        cases n with
        | zero => cases h₁ : first xs ys <;> simp [first,h₁] at h
        | succ n =>
          have e : first xs ys = some n := by
            cases h₁ : first xs ys <;> simp [first,h₁] at h ⊢
            assumption
          obtain ⟨ne,prior⟩ := ih e
          refine ⟨by simpa,?_⟩
          intro i lt
          cases i with
          | zero => rfl
          | succ i => simpa using prior i (Nat.lt_of_succ_lt_succ lt)
      · simp [first,eq] at h
        subst n
        simp [eq]

private def changed (fields : List (String × Bool)) :=
  toJson ((fields.filter Prod.snd).map Prod.fst)

private def tables (a b : IBF.Tables) :=
  changed [("literals",a.literals != b.literals), ("node-ids",a.nodes != b.nodes),
    ("trace-events",a.events != b.events)]

private def frame (a b : IBF.Frame) :=
  changed [("metadata",a.metadata != b.metadata),("optional",a.optional != b.optional),
    ("keywords",a.keywords != b.keywords || a.keywordFlags != b.keywordFlags),
    ("locals",a.locals != b.locals),("local-states",a.states != b.states),
    ("handlers",a.handlers != b.handlers),("captures",a.captures != b.captures),
    ("paths",a.paths != b.paths)]

-- Use the existing instruction decoder. An unsupported opcode prevents
-- this extra location, without invalidating the record-level finding.
private def words (i : Linear.Insn) :=
  let w := i.prepend Linear.empty
  (w.code,w.calls,w.count)

private def location : Nat → List Linear.Insn → List Linear.Insn → Option Json
  | _, [], [] => none
  | pc, x::xs, y::ys =>
    if words x == words y then location (pc + x.width) xs ys
    else some <| Json.mkObj [("pc",toJson pc),("before",.str x.name),("after",.str y.name)]
  | pc, xs, ys => some <| Json.mkObj [("pc",toJson pc),
      ("before",toJson (xs.head?.map (·.name))),("after",toJson (ys.head?.map (·.name)))]

private def instruction (a b : Body) : Option Json := do
  location 0 (← Linear.decode a) (← Linear.decode b)

private def sections (a b : Body) : List (String × Json) :=
  let flags := changed [("frame",a.frame != b.frame),("code",a.size != b.size || a.code != b.code),
    ("calls",a.count != b.count || a.calls != b.calls)]
  [("sections",flags)] ++ (if a.frame != b.frame then [("frame",frame a.frame b.frame)] else []) ++
    ((instruction a b).map (fun p => ("instruction",p))).toList

private def view (a b : Image) (row : Option Nat) : Json :=
  let extra := match row with
    | none => []
    | some i =>
      let info := match a.records[i]?, b.records[i]? with
        | some x, some y => sections x y
        | _, _ => [("sections",toJson ["record-count"])]
      ("record",toJson i) :: info
  .mkObj <| [("tables",tables a.pool b.pool),
    ("records",toJson [a.records.length,b.records.length])] ++ extra

def diagnose (opts : IBF.Options) (left right : IBF.Input) : Option (Option Nat × Json) := do
  let a ← (IBF.parse opts left).toOption
  let b ← (IBF.parse opts right).toOption
  if a = b then return ← none
  let row := first a.records b.records
  return (row, view a b row)

theorem different {opts : IBF.Options} {left right : IBF.Input} {row : Option Nat} {d : Json}
    (ok : diagnose opts left right = some (row,d)) :
    ∃ a b, IBF.parse opts left = .ok a ∧ IBF.parse opts right = .ok b ∧ a ≠ b ∧
      d = view a b row ∧ ∀ i, row = some i →
        a.records[i]? ≠ b.records[i]? ∧ ∀ j < i, a.records[j]? = b.records[j]? := by
  cases hl : IBF.parse opts left <;> cases hr : IBF.parse opts right <;>
    simp [diagnose,hl,hr,Except.toOption] at ok
  rename_i x y
  by_cases eq : x = y
  · simp [eq] at ok
  simp [eq] at ok
  obtain ⟨rfl,rfl⟩ := ok
  exact ⟨x,y,rfl,rfl,eq,rfl,fun _ found => earliest found⟩

def report (flags : Nat) (left right : IBF.Input) : Json :=
  match diagnose ⟨flags &&& 1 != 0, flags &&& 2 != 0⟩ left right with
  | some (_,row) => Json.mkObj [("status",.str "different"),("difference",row)]
  | none => Json.mkObj [("status",.str "unavailable")]

end Flow.Differences
