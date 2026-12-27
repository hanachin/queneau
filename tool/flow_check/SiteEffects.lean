import SitePredicates

/-! Stack effects for the symbolic search and the concrete execution
    proof. Only the symbolic search can see a collapsed value marker. -/
namespace Site
open Flow

-- A stack island consumes no input from below its entry and produces
-- exactly one value. In particular it cannot steal a receiver, mutate a
-- saved argument with setn, or forward a block.
def effect (l : Label) : Option (Nat × Nat) := do
  if ["putobject","putnil","putself","putobject_INT2FIX_0_","putobject_INT2FIX_1_",
      "getlocal_WC_0","getlocal_WC_1","getlocal","getinstancevariable","getglobal",
      "opt_getconstant_path","dupstring","dupchilledstring","duparray","duphash"].contains l.opcode then
    return (0,1)
  match l.opcode, l.operands with
  | "checked-value", [] => return (0,1)
  | "dup", [] => return (1,2)
  | "anytostring", [] => return (2,1)
  | "objtostring", [.call _ 20 0 []] => return (1,1)
  | "send", [.call (_+1) flags n [],.word 0] =>
    guard ([16,20,28].contains flags)
    return (n+1,1)
  | "concatstrings", [.word n] | "newarray", [.word n] | "newhash", [.word n] => return (n,1)
  | _, _ => none

def expression (xs : Array Label) : Bool := Id.run do
  let mut h := 0
  for op in xs do
    let some (take,give) := effect op | return false
    if take > h then return false
    h := h - take + give
  return h == 1

namespace Exec.Stack.Operands

def effect (l : Label) : Option (Nat × Nat) :=
  match l.opcode,l.operands with
  | "putself",[] | "putnil",[] | "putobject_INT2FIX_0_",[] | "putobject_INT2FIX_1_",[]
  | "putobject",[.word _] | "getlocal_WC_0",[.word _] | "getlocal",[.word _,.word 0] =>
    some (0,1)
  | "dup",[] => some (1,2)
  | "getlocal_WC_1",_ | "getinstancevariable",_ | "getglobal",_ | "opt_getconstant_path",_
  | "dupstring",_ | "dupchilledstring",_ | "duparray",_ | "duphash",_
  | "objtostring",_ | "anytostring",_ | "send",_
  | "concatstrings",_ | "newarray",_ | "newhash",_ => Site.effect l
  | _,_ => none

-- Labels in reverse execution order. Start with an empty temporary
-- stack so an expression cannot borrow even one word from its caller.
def height : List Label → Option Nat
  | [] => some 0
  | l :: older => do
    let h ← height older
    let (take,give) ← effect l
    guard (take ≤ h)
    return (h-take+give)

end Exec.Stack.Operands
end Site
