import SiteDetails
import ScopeWire
import BlockGuards

/-! Block and single-operation proofs use specialized IBF, not the
    generic send instructions of Site.Exec. Report the actual checked
    records and keep the inputs of each block entry distinct. -/
namespace ContractDetails
open Lean (Json toJson)
open Site.Details (duty witness unavailable)

private def conversion (a b : IBF.Raw) : Option Json := do
  let _ ← StringConversion.check a b
  let i := (a.records.zip b.records).findIdx (fun (x,y) => decide (x ≠ y))
  let effect ← if (StringConversion.deleted a b i).isSome then
      pure [("omission",toJson (Site.Exec.Omission.duties.map duty))]
    else do
      let ⟨r,_⟩ ← Contracts.provePair a b i
      pure [("pc",toJson r.need.pc),("required",.str <| Flow.Scoped.describe r.need.result)]
  return Json.mkObj <| [("record",toJson i),("subject",.str "to_s"),
    ("requires",toJson ["string-conversion"])] ++ effect

private def retained (args : List String) (a b : IBF.Raw) (i : Nat) : Option Json := do
  let ⟨r,_⟩ ← Contracts.provePair a b i
  let clause ← args.find? fun arg => (ReturnLaw.check a b [arg]).isSome
  let (name,_) ← ReturnLaw.parse clause
  return Json.mkObj [("record",toJson i),("subject",.str name),("pc",toJson r.need.pc),
    ("required",.str (Flow.Scoped.describe r.need.result)),("requires",toJson [clause])]

private def block (i : Nat) (method : String) (params args : List String) : Json :=
  Json.mkObj [("record",toJson i),("subject",.str method),("parameters",toJson params),
    ("scope",.str "each-entry"),("requires",toJson args)]

private def ordinary (args : List String) (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) : Option Json := do
  let method ← YieldGuards.caller a b i x
  let needed := witness args (fun keep => (YieldGuards.check keep a b i x y).isSome)
  let parameters := (List.range x.frame.locals.size).filterMap fun slot => do
    let name ← YieldGuards.parameter a.literals x slot
    guard (needed.contains (Repeat.inputKey method name true) ||
      needed.contains (Repeat.inputKey method name false))
    return name
  return block i method parameters needed

private def protectedBlock (args : List String) (left right : IBF.Input) : Option Json := do
  let .ok (some a) := Site.read left | none
  let .ok (some b) := Site.read right | none
  let _ ← YieldLaw.check args a b
  let i := (a.bodies.zip b.bodies).findIdx (fun (x,y) => decide (x ≠ y))
  let program ← Repeat.decode a i
  let x ← a.bodies[i]?
  let plan ← Repeat.spec.plan x
  let name ← Repeat.parameter a.pool x plan.gate
  let needed := witness args (fun keep => (YieldLaw.check keep a b).isSome)
  return block i program.shape.visit [name] needed

private def details (m : Nat) (args : List String) (left right : IBF.Input) : Option (Array Json) := do
  if m == 8192 then return #[← protectedBlock args left right]
  let a ← (IBF.decode left).toOption
  let b ← (IBF.decode right).toOption
  if m == 536870912 then return #[← BlockGuards.details args a b]
  if m == 16 then
    guard (args.contains "string-conversion")
    return #[← conversion a b]
  guard (if m == 32 then ReturnLaw.batch a b args else m == 16384 && YieldGuards.batch a b args)
  let mut rows := #[]
  for ((x,y),i) in (a.records.zip b.records).zipIdx do
    if x = y then continue
    let row ← if m == 32 then retained args a (ReturnLaw.isolated a i y) i else ordinary args a b i x y
    rows := rows.push row
  return rows

def report (m : Nat) (args : List String) (left right : IBF.Input) : Json := Id.run do
  if ![16,32,8192,16384,536870912].contains m then return Site.Details.report m args left right
  let some rows := details m args left right | return unavailable
  let result := Json.mkObj [("status",.str "checked"),("changed",toJson rows.size),("sites",.arr rows)]
  return if result.compress.utf8ByteSize < 1048500 then result else unavailable

end ContractDetails
