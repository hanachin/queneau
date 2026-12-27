import Flow
import Lean.Data.Json

open Lean Flow

private def operand : Json → Except String Operand
  | .arr #[mid, flags, argc, keys] => do
    return .call (← mid.getNat?) (← flags.getNat?) (← argc.getNat?) (← fromJson? keys)
  | j => return .word (← j.getNat?)

private def node : Json → Except String Node
  | .arr #[.arr label, edges] => do
    let op :: event :: args := label.toList | throw "incomplete label"
    let l : Label := ⟨← op.getStr?, ← event.getNat?, ← args.mapM operand⟩
    return ⟨l, ← fromJson? edges⟩
  | _ => throw "expected a label and successors"

private instance : FromJson Node := ⟨node⟩

def Flow.decode : Json → Except String Request
  | .arr #[count, ids, graphs, witness] => do
    return ⟨← count.getNat?, ← fromJson? ids, ← fromJson? graphs, ← fromJson? witness⟩
  | _ => throw "expected ISeq count, changed indices, graphs and witness"
