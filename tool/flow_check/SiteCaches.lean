import SiteProgram

/-! An ivar instruction owns an inline cache on MRI 4.1. Removing
    a read shifts the later indices, including writes and definedivar.
    Represent the slot by its position among these instructions only
    when that reconstructs every original operand in the same body.
    No cache is shared by the semantic model. The token denotes a site,
    never a single replacement slot for the whole method. -/
namespace Site.Caches
open Flow

-- Outside the unsigned MRI operand range. Round-trip validation also
-- protects the representation for hand-constructed inputs.
def token : Nat := 2^64

def slot : Label → Option Nat
  | ⟨"getinstancevariable",_,[.word _,.word n]⟩
  | ⟨"setinstancevariable",_,[.word _,.word n]⟩
  | ⟨"definedivar",_,[.word _,.word n,.word _]⟩ => some n
  | _ => none

private def assign (l : Label) (n : Nat) : Label :=
  match l.operands with
  | id :: _ :: tail => {l with operands := id :: .word n :: tail}
  | _ => l

-- Both directions retain the frame (including the declared count),
-- the label's name, event, identifier and possible defined? operand,
-- and every word PC and destination.
private def renumber (pack : Bool) (b : Body) : Body := Id.run do
  let mut code := #[]
  let mut next := 0
  for op in b.code do
    if let some i := slot op.label then
      if !pack && i != token then return b
      if pack && i != next then return b
      code := code.push {op with label := assign op.label (if pack then token else next)}
      next := next+1
    else
      code := code.push op
  if b.frame.metadata[16]? != some next then return b
  return {b with code}

def pack (b : Body) := renumber true b
def restore (b : Body) := renumber false b

def restoreImage (a : Image) : Image := {a with bodies := a.bodies.map restore}

def enabled (args : List String) : Bool :=
  args.any fun n => n.startsWith "pure:@" && !n.startsWith "pure:@@"

def project (args : List String) (a : Image) : Option Image := do
  if !enabled args then return a
  guard (!a.bodies.any (fun b => b.code.any (fun op => slot op.label == some token)))
  let bs := a.bodies.map pack
  guard (bs.map restore = a.bodies)
  return {a with bodies := bs}

def recover (args : List String) (v : Image) : Image :=
  if enabled args then restoreImage v else v

theorem lossless {args : List String} {a v : Image} (ok : project args a = some v) :
    recover args v = a := by
  cases a with
  | mk p bs =>
    cases h : enabled args <;> simp [project,guard,h,Option.bind_eq_some_iff] at ok
    · subst v; simp [recover,h]
    · obtain ⟨_,eq,rfl⟩ := ok
      simp [recover,h,restoreImage,eq]

theorem unique {args : List String} {a b v : Image}
    (l : project args a = some v) (r : project args b = some v) : a = b :=
  (lossless l).symm.trans (lossless r)

end Site.Caches
