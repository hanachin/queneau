import Images

/-! Development-only, field-by-field view for comparison with a snapshot
    of CRuby's live structures. Never use the writer to obtain field values.
    Physical reference numbers match the probe's pointer-to-slot mapping. -/
namespace Audit
open IBF

private def line (out : IO.FS.Handle) (tag : String) (xs : Array Nat) : IO Unit := do
  let mut s := tag
  for n in xs do s := s ++ " " ++ toString n
  out.putStrLn s

private def numbers (bs : ByteArray) := bs.data.map UInt8.toNat

-- Exercise the actual lowering pass, resolving canonical references back
-- to MRI slots. In particular a G row has the call itself, not its index.
private def flowRows (out : IO.FS.Handle) (r : Raw) (b : Body) : IO Unit := do
  unless Flow.Images.supported b do return
  let some rows := Flow.Images.graph b | return
  let slot := fun (id : Nat) => r.layout.objectOrder[id]!
  line out "F" #[]
  for (pc, node) in rows do
    let id := names.idxOf node.label.opcode
    let some (_, types) := opcodes[id]? | throw <| IO.userError "graph opcode"
    let mut fields := #[pc, id, node.label.event, node.edges.length] ++ node.edges.toArray
    for arg in node.label.operands, kind in types.toList do
      match arg with
      | .word v => fields := fields.push (if "HVI".contains kind then slot v else v)
      | .call mid flags argc keys =>
        fields := fields ++ #[slot (mid-1)+1, flags, argc, keys.length] ++ keys.toArray.map slot
    line out "G" fields

private def body (out : IO.FS.Handle) (r : Raw) (i : Nat) (b : Body) : IO Unit := do
  let slot := fun (id : Nat) => r.layout.objectOrder[id]!
  let f := b.frame
  let m := f.metadata
  let some p := r.layout.positions[i]? | throw <| IO.userError "positions"
  let some nodes := r.nodes[i]? | throw <| IO.userError "node ids"
  let flags := (Array.range 15).map fun j => (m[1]! >>> j) % 2
  line out "B" (#[b.size, b.count, m[0]!] ++ flags ++ m.extract 2 7 ++
    #[slot m[7]!, m[8]!, slot m[9]!] ++ m.extract 10 22)
  line out "P" #[p.first, nodes.root, p.beginLine, p.beginColumn, p.endLine, p.endColumn]
  let mut pc := 0
  let mut k := 0
  let mut ci := 0
  let mut row := p.first
  for j in [:p.deltas.size] do
    let op := b.code[k]!
    let mask := b.code[k+1]! + r.events[i]![j]!.toNat
    if let some d := p.deltas[j]! then
      row := if d % 2 == 0 then row + d / 2 else row - (d / 2 + 1)
    let mut fields := #[pc, op, mask, row]
    k := k + 2
    let types := opcodes[op]!.2
    for kind in types.toList do
      if kind == 'C' then
        fields := fields.push ci
        ci := ci + 1
      else
        let v := b.code[k]!
        fields := fields.push (if "HVI".contains kind then slot v else v)
        k := k + 1
    line out "I" fields
    pc := pc + 1 + types.length
  unless pc == b.size && k == b.code.size do throw <| IO.userError "code"
  flowRows out r b
  line out "O" (numbers f.optional)
  line out "K" (numbers f.keywordFlags ++ f.keywords.map slot)
  line out "D" (numbers nodes.deltas)
  line out "L" (f.locals.map slot)
  line out "V" (numbers f.states)
  line out "H" f.handlers
  k := 0
  for _ in [:b.count] do
    let mid := b.calls[k]!
    if mid == 0 then
      line out "C" #[0]
      k := k + 1
    else
      let stop := k + 4 + b.calls[k+3]!
      line out "C" (#[slot (mid-1) + 1] ++ b.calls.extract (k+1) (k+4) ++
                    (b.calls.extract (k+4) stop).map slot)
      k := stop
  let captures := r.layout.captureOrder[i]!.zip f.captures
  line out "U" ((captures.qsort (fun x y => x.1 < y.1)).flatMap fun (_, id, flags) => #[slot id, flags])
  let mut path := #[]
  k := 0
  for _ in [:m[18]!] do
    let n := f.paths[k]! / 2
    path := path ++ #[n, f.paths[k]! % 2] ++ (f.paths.extract (k+1) (k+n+1)).map slot
    k := k+n+1
  line out "A" path

private def literal (r : Raw) (obj : Literal) : IO (Array Nat) := do
  let slot := fun (id : Nat) => r.layout.objectOrder[id]!
  let t := obj.tag
  let mut xs := #[t % 32, t / 32 % 2, t / 64 % 2, t / 128]
  let f := obj.fields
  match t % 32 with
  | 5 | 20 =>
    if f[0]! > 12 then
      let some name := r.literals[f[0]!-12]? | throw <| IO.userError "encoding name"
      xs := xs ++ #[0, name.bytes.size] ++ numbers name.bytes
    else xs := xs ++ #[1, f[0]!]
    xs := xs.push f[1]!
  | 6 => xs := xs ++ #[f[0]!, slot f[1]!]
  | 7 | 8 | 14 | 15 => xs := xs ++ f.map slot
  | 9 => xs := xs ++ #[slot f[2]!, slot f[3]!, f[4]!]
  | 26 =>
    for j in [:f.size] do xs := xs.push (if j % 2 == 1 then slot f[j]! else f[j]!)
  | _ => xs := xs ++ f
  return xs ++ numbers obj.bytes

private def audit (path : String) : IO Unit := do
  let some stamp := (path.splitOn ".").getLast?.bind String.toNat? | throw <| IO.userError "stamp"
  let input : Input := ⟨← IO.FS.readBinFile path, stamp⟩
  let r ← IO.ofExcept (decode input)
  let copy ← IO.ofExcept (encode r)
  unless copy = input do throw <| IO.userError "round trip"
  IO.FS.withFile (path ++ ".lean") .write fun out => do
    line out "S" #[r.layout.stamp]
    for b in r.records, i in [:r.records.length] do body out r i b
    let entries := r.layout.objectOrder.zip r.literals
    for (_, obj) in entries.qsort (fun a b => a.1 < b.1) do line out "T" (← literal r obj)

end Audit

def main (args : List String) : IO Unit := do
  for path in args do
    try Audit.audit path
    catch e => throw <| IO.userError s!"{path}: {e}"
