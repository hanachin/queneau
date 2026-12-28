import ScopeProof
import Lean.Data.Json

/-! A single-use exchange. The pending proof keeps the actual two inputs.
    Identifiers bind responses to a request and the Ruby analysis snapshot;
    none of those identifiers replace the proof over the two byte arrays. -/
namespace Flow.Scoped
open Lean Contracts

deriving instance ToJson, FromJson for Forward.Layout
deriving instance ToJson, FromJson for Forward.Binding
deriving instance ToJson, FromJson for Call
deriving instance ToJson, FromJson for Address

def describe : Return → String
  | .nonNil => "non-nil"
  | .nonFalse => "non-false"
  | .truthy => "truthy"

def parseReturn : String → Except String Return
  | "non-nil" => .ok .nonNil
  | "non-false" => .ok .nonFalse
  | "truthy" => .ok .truthy
  | _ => .error "unknown result"

theorem roundtrip (r : Return) : parseReturn (describe r) = .ok r := by cases r <;> rfl

structure Ticket where
  request : Nat
  scope : String
  deriving ToJson, FromJson, DecidableEq

structure Pending where
  ticket : Ticket
  left : IBF.Input
  right : IBF.Input
  guards : Bool
  conditions : List Question
  internal : List Nat
  valid : Complete guards left right conditions internal

structure Reply where
  ticket : Ticket
  answers : List Answer

def authorize (p : Pending) (reply : Reply) : Bool :=
  decide (p.ticket = reply.ticket) && responds p.conditions reply.answers

theorem discharged {p : Pending} {r : Reply} (ok : authorize p r) :
    p.ticket = r.ticket ∧
    ∃ a b, IBF.decode p.left = .ok a ∧ IBF.decode p.right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧
      ∀ t ∈ (a.records.zip b.records).zipIdx, Agreement a.literals t.1.1 t.1.2 t.2 r.answers := by
  simp only [authorize, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1,agreement p.valid ok.2⟩

def readAnswer (j : Json) : Except String Answer := do
  let site : Address ← j.getObjValAs? Address "site"
  let kind ← j.getObjValAs? String "given"
  return ⟨site,← parseReturn kind⟩

def readReply (input : String) : Except String Reply := do
  let j ← Json.parse input
  let ticket ← j.getObjValAs? Ticket "ticket"
  let answers ← j.getObjValAs? (List Json) "answers"
  return ⟨ticket, ← answers.mapM readAnswer⟩

def openRequest (guards : Bool) (ticket : Ticket) (left right : IBF.Input) : Option Pending := do
  let ⟨(qs,internal),proof⟩ ← prepare guards left right
  return ⟨ticket,left,right,guards,qs,internal,proof⟩

def ask (guards : Bool) (ticket : Ticket) (left right : IBF.Input) : Json × Option Pending :=
  match openRequest guards ticket left right with
  | none => (.mkObj [("ticket",toJson ticket),("status",.str "unsupported")],none)
  | some p =>
    let questions := p.conditions.map fun q => Json.mkObj [
      ("site",toJson q.atCall),("required",.str (describe q.required))]
    let localRows := if p.internal.isEmpty then [] else [("internal",toJson p.internal)]
    (.mkObj ([("ticket",toJson ticket),("status",.str "pending"),
             ("conditions",toJson questions)] ++ localRows),some p)

def confirm (p : Option Pending) (s : String) : Option Nat := do
  let plan ← p
  let r ← (readReply s).toOption
  guard (authorize plan r)
  return plan.conditions.length

theorem checked {p s n} (ok : confirm p s = some n) :
    ∃ plan r, p = some plan ∧ readReply s = .ok r ∧ authorize plan r ∧
      plan.conditions.length = n ∧ n ≠ 0 := by
  cases p with
  | none => contradiction
  | some plan =>
    cases hr : readReply s with
    | error => simp [confirm,hr,Except.toOption] at ok
    | ok r =>
      simp [confirm,hr,Except.toOption,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨passed,rfl⟩ := ok
      refine ⟨plan,r,rfl,rfl,passed,rfl,?_⟩
      obtain ⟨_,_,_,_,_,_,_,nonempty,_⟩ := plan.valid
      simpa using nonempty

end Flow.Scoped
