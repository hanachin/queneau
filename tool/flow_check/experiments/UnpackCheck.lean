import BodySelected
import experiments.FrameVM
import experiments.Observation
import Lean.Data.Json

/-! Fixed MRI fixtures only. Consume the same IBF and compare both
    the physical stack after each expandarray and the final locals.
    The Ruby side never reads or evaluates project code. -/
namespace UnpackCheck
open Flow Flow.Machine Site Site.Exec Stack Unpack
open Lean (Json toJson)

abbrev Memory := Array (List Value)

def material (heap : Memory) : Value → String
  | .ref id => "[" ++ String.intercalate "," ((heap[id]?.getD []).map FrameCheck.value) ++ "]"
  | x => FrameCheck.value x

def expanded (b : Body) (pc : Nat) (d : Form) (xs : List Value) : Option (State Memory) := do
  let path ← Unpack.trace b pc
  let input := path.view xs
  let s : State Memory := ⟨[.ref 0],#[],.nil,#[input]⟩
  let .ok t := Model.execute (Model.memory 0) d s | none
  return t

def one (b : Body) (xs : List Value) : Option Json := do
  let mut stacks := #[]
  let mut locals := #[]
  for op in b.code do
    if let some shape := Unpack.decode op.label then
      let t ← expanded b op.pc shape xs
      stacks := stacks.push <| toJson (op.pc,t.stack.map FrameCheck.value)
    if let ⟨"setlocal_WC_0",_,[.word (n+3)]⟩ := op.label then
      let (pc,l) ← Local.assignment b (fun _ => true) n op
      let r ← Unpack.select b pc l
      let t ← expanded b r.first r.form xs
      let selected ← t.stack[r.index]?
      locals := locals.push (material t.world selected)
  guard (!stacks.isEmpty && !locals.isEmpty)
  return Json.mkObj [("stack",Json.arr stacks),("values",toJson locals)]

def samples (b : Body) : Option Json := do
  let items : List Value := [.integer 10,.nil,.bool false,.integer 12,.bool true,
    .integer 13,.integer 14,.integer 15]
  let mut rows := #[]
  for size in [:items.length+1] do
    for shift in [:2] do
      rows := rows.push (← one b ((items.take size).drop shift))
  return .arr rows

end UnpackCheck

def main (argv : List String) : IO Unit := do
  let [path] := argv | throw <| IO.userError "expected fixture path"
  let .ok (some a) := Site.read (← Observation.input path) | throw <| IO.userError "invalid IBF"
  let mut pairs := #[]
  for b in a.bodies do
    let some name := FrameCheck.methodName a b | continue
    let some cases := UnpackCheck.samples b | throw <| IO.userError s!"unsupported {name}"
    pairs := pairs.push (name,cases)
  IO.println (Lean.Json.mkObj pairs.toList).compress
