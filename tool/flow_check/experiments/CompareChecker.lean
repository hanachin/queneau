import Lean.Util.CollectAxioms
import Lean.Util.Path
import Lean.Environment
import Lean.Elab.Deriving.BEq

/-! Compare the declarations reached through types and bodies from a
    named constant in two already built copies of Main. This observes
    the Lean environment, not the generated C, native code or Ruby. -/

open Lean

deriving instance BEq for QuotKind, QuotVal, InductiveVal, ConstantInfo

private def load (path : System.FilePath) : IO Environment := do
  unless ← (path / "Main.olean").pathExists do
    throw <| IO.userError s!"missing Main.olean in {path}"
  let system ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set (path :: system)
  importModules #[{module := `Main}] {}

private def names (env : Environment) (root : Name) : IO NameSet := do
  unless env.contains root do throw <| IO.userError s!"unknown root: {root}"
  return (((CollectAxioms.collect root).run env).run {}).2.visited

def main (args : List String) : IO UInt32 := do
  let [before, after, name] := args
    | throw <| IO.userError "usage: lean --run CompareChecker.lean BEFORE AFTER NAME"
  let a ← load before
  let b ← load after
  let left ← names a name.toName
  let right ← names b name.toName
  let mut changes := 0
  for k in left ++ right do
    if left.contains k && right.contains k then
      let some c := a.find? k | throw <| IO.userError s!"missing declaration: {k}"
      let some d := b.find? k | throw <| IO.userError s!"missing declaration: {k}"
      if c == d then continue
    changes := changes + 1
    if changes ≤ 8 then IO.println k
  IO.println s!"{name}: {left.toList.length} before, {right.toList.length} after, {changes} differences"
  return if changes == 0 then 0 else 1
