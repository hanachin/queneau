import Machine

/-! Development-only differential test. The runtime is deliberately
    closed: no fallback for an unexpected operation or a Ruby method. -/
namespace Live
open Flow Flow.Machine

private def value : Value → String
  | .nil => "n"
  | .bool true => "t"
  | .bool false => "f"
  | .integer n => toString n
  | .ref _ => "object"

private def parse (s : String) : IO Value :=
  match s with
  | "n" => pure .nil
  | "t" => pure (.bool true)
  | "f" => pure (.bool false)
  | _ => match s.toInt? with
    | some n => pure (.integer n)
    | none => throw (IO.userError "invalid fixture value")

-- Fixtures use a fresh process with the standard implementations of
-- these two operations. Neither rule is used to decide a correction.
private def runtime : Runtime Unit where
  interrupt := .ok
  primitive := fun _ l s => do
    let v :: rest := s.stack | throw .invalid
    let result ← match l.opcode with
      | "opt_nil_p" => pure (decide (v = .nil))
      | "opt_not" => pure (!v.truth)
      | _ => throw .invalid
    return {s with stack := .bool result :: rest}

-- Replay the trace to recover physical PCs for differential testing.
-- PC values themselves are deliberately not observable in the theorem.
private def render (xs : List Linear.Insn) (pool : Pool) :
    Log Unit → Nat → State Unit → IO Unit
  | .emit e rest, pc, s => do
    let some node := Linear.atWord xs pc | throw <| IO.userError "unknown PC"
    let mut msg := s!"I {pc} {e.label.opcode}"
    for x in e.stack do msg := msg ++ " " ++ value x
    IO.println msg
    if e.poll then IO.println "P"
    match (step pool runtime node.label s).2, rest with
    | .take k next, _ =>
      let some dst := node.edges[k]? | throw <| IO.userError "bad edge"
      render xs pool rest dst next
    | .stop _, .stop (.returned v _) => IO.println ("R " ++ value v)
    | _, _ => throw <| IO.userError "unexpected stop"
  | _, _, _ => throw <| IO.userError "no result"

private def check (path : String) (values : List Value) : IO Unit := do
  let some stamp := (path.splitOn ".").getLast?.bind String.toNat? | throw <| IO.userError "stamp"
  let input : IBF.Input := ⟨← IO.FS.readBinFile path, stamp⟩
  let r ← IO.ofExcept (IBF.decode input)
  let [_, b] := r.records | throw <| IO.userError "expected one method"
  unless Images.supported b && b.frame.metadata[15]? == some 2 do
    throw <| IO.userError "unexpected frame"
  let some xs := Linear.decode b | throw <| IO.userError "unsupported instructions"
  for x in values do
    for y in values do
      let s : State Unit := ⟨[], #[y,x], .ref 0, ()⟩
      let some trace := Machine.run r.literals runtime b 128 s | throw <| IO.userError "body"
      IO.println s!"A {value x} {value y}"
      render xs r.literals trace 0 s

end Live

def main (args : List String) : IO Unit := do
  let vals :: files := args | throw <| IO.userError "missing arguments"
  let inputs ← (vals.splitOn ",").mapM Live.parse
  for f in files do
    try Live.check f inputs
    catch e => throw <| IO.userError s!"{f}: {e}"
