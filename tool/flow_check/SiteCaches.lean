import SiteProgram

/-! An ivar instruction owns an inline cache on MRI 4.1. Removing
    a read shifts the later indices, including writes and definedivar.
    Represent the slot by its position among these instructions only
    when that reconstructs every original operand in the same body.
    No cache is shared by the semantic model. The token denotes a site,
    never a single replacement slot for the whole method. -/
namespace Site.Catalog
def branchName := "unobserved-branch-polls"
def forwardName := "unobserved-forward-jumps"
end Site.Catalog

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

-- An ensure can reserve slots before the protected body is compiled
-- and use them after it. Keep the rotation in the token. Other
-- permutations or a shared/sparse layout retain their original IDs.
def rotate (size base pos : Nat) :=
  if base + pos < size then base + pos else base + pos - size

theorem private_slots {n b i j : Nat} (start : b < n) (hi : i < n) (hj : j < n) :
    rotate n b i < n ∧ (rotate n b i = rotate n b j ↔ i = j) := by
  unfold rotate
  split <;> split <;> omega

-- Both directions retain the frame (including the declared count),
-- the label's name, event, identifier and possible defined? operand,
-- and every word PC and destination.
private def renumber (pack : Bool) (b : Body) : Body := Id.run do
  let some n := b.frame.metadata[16]? | return b
  let mut code := #[]
  let mut next := 0
  let mut base := 0
  for op in b.code do
    if let some i := slot op.label then
      if next == 0 then base := if pack then i else i - token
      if n ≤ base || n ≤ next then return b
      let raw := rotate n base next
      if i != (if pack then raw else token + base) then return b
      code := code.push {op with label := assign op.label (if pack then token + base else raw)}
      next := next+1
    else
      code := code.push op
  if n != next then return b
  return {b with code}

def pack (b : Body) := renumber true b
def restore (b : Body) := renumber false b

-- The count may change when two instructions in different arms are
-- represented by a single site at a join. Check it from the actual
-- instruction list on EACH side. A raw, shared or sparse table cannot
-- satisfy this check. Keep all other metadata, including local states.
def slots (b : Body) := b.code.toList.filterMap fun op => slot op.label

def withCount (b : Body) (n : Nat) : Body :=
  {b with frame := {b.frame with metadata := b.frame.metadata.setIfInBounds 16 n}}

def recount (b : Body) := withCount b (slots b).length

def derived (b : Body) : Bool :=
  let ids := slots b
  ids.head?.any (fun key => token ≤ key && key-token < ids.length &&
    ids.all (· == key)) &&
  decide (b.frame.metadata[16]? = some ids.length) &&
  decide (recount (withCount b 0) = b)

theorem recover_count {b : Body} (ok : derived b) :
    recount (withCount b 0) = b := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem allocation {b : Body} (ok : derived b) :
    b.frame.metadata[16]? = some (slots b).length ∧
    ∃ base, base < (slots b).length ∧
      (∀ key ∈ slots b, key = token + base) ∧
      ∀ i j, i < (slots b).length → j < (slots b).length →
        (rotate (slots b).length base i = rotate (slots b).length base j ↔ i = j) := by
  simp only [derived,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨key,_,⟨lo,hi⟩,every⟩,size⟩,_⟩ := ok
  refine ⟨size,key-token,hi,?_,fun _ _ l r => (private_slots hi l r).2⟩
  intro k mem
  rw [every k mem,Nat.add_sub_of_le lo]

theorem unique_count {a b : Body} (left : derived a) (right : derived b)
    (same : withCount a 0 = withCount b 0) : a = b := by
  exact (recover_count left).symm.trans ((congrArg recount same).trans (recover_count right))

def enabled (args : List String) : Bool :=
  args.contains Catalog.branchName || args.contains Catalog.forwardName ||
  args.any fun n => n.startsWith "pure:@" && !n.startsWith "pure:@@"

-- Physical instruction order need not be the order in which MRI
-- allocated the slots. Move a checked nonzero rotation out of the
-- labels for comparisons across a control-flow rewrite.
def anchor (b : Body) : Option Nat := do
  let k ← (slots b).head?
  guard (k > token && derived b)
  return k

theorem anchor_derived {b : Body} {k : Nat} (ok : anchor b = some k) :
    (slots b).head? = some k ∧ token < k ∧ derived b := by
  simpa [anchor,guard,Option.bind_eq_some_iff] using ok

def relabel (b : Body) (key : Nat) : Body :=
  {b with code := b.code.map fun op =>
    if (slot op.label).isSome then {op with label := assign op.label key} else op}

def hide (b : Body) := if (anchor b).isSome then relabel b token else b

def revive (b : Body) (key : Option Nat) : Body :=
  restore (match key with | some k => relabel b k | none => b)

def restoreImage (a : Image) : Image :=
  rawImage a.pool (a.bodies.mapIdx fun i b => revive b (a.cacheKeys[i]?.join))

def stage (a : Image) (shift : Bool) : Image :=
  let packed := a.bodies.map pack
  if shift then
    {a with bodies := packed.map hide, cacheKeys := packed.map anchor}
  else {a with bodies := packed}

def project (args : List String) (a : Image) : Option Image := do
  if !enabled args then return a
  guard a.cacheKeys.isEmpty
  guard (!a.bodies.any (fun b => b.code.any (fun op => (slot op.label).any (· ≥ token))))
  let v := stage a (args.contains Catalog.branchName || args.contains Catalog.forwardName)
  guard (restoreImage v = a)
  return v

def recover (args : List String) (v : Image) : Image :=
  if enabled args then restoreImage v else v

theorem lossless {args : List String} {a v : Image} (ok : project args a = some v) :
    recover args v = a := by
  cases h : enabled args <;> simp [project,guard,h,Option.bind_eq_some_iff] at ok
  · subst v; simp [recover,h]
  · obtain ⟨_,_,eq,rfl⟩ := ok
    simp [recover,h,eq]

theorem unique {args : List String} {a b v : Image}
    (l : project args a = some v) (r : project args b = some v) : a = b :=
  (lossless l).symm.trans (lossless r)

end Site.Caches
