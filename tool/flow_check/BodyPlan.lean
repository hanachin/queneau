import BodySegments
import DecisionModel
import HoistModel

/-! Untrusted search hints for the whole-body proof. Keep every shared
    load in the instruction stream, especially the argument of a changed
    raise. A producer is checked against its original labels and is never
    evaluated as a marker. -/
namespace Site.Exec
open Flow

-- Preceding instructions that establish the receiver or arguments.
def setup : Rule → Array Label
  | .exception load _ | .number load _ => load
  | _ => #[]

def core : Rule → Rule
  | .exception _ n => .exception #[] n
  | .number _ test => .number #[] test
  | other => other

inductive Part where
  | same
  | endPC
  | terminal (event : Nat)
  | law (first : Nat) (rule : Rule) (u v : Nat)
  | guard (kind : Nat) (g h : Graph) (u v : Nat)
  | read (c : Reads.Change) (i j u v : Nat)
  | skip (c : Fallthrough.Change) (u v : Nat)
  | observed (c : Predicate.Change) (i j : Nat)
  | identity (c : Identity.Change) (u v : Nat)
  -- A repeated value on one arm of a conditional. Record both
  -- test PCs, the end of the replay, and the two interval ends.
  | pick (q : Answer.Rebuild) (i j k u v : Nat)
  | decision (d : Decision.Cut) (i j : Nat)
  | hoist (q : Hoist.Cut)

structure Point where
  x : Nat
  y : Nat
  part : Part

abbrev Plan := List Point

def link (plan : Plan) (x y : Nat) := plan.any fun row => row.x == x && row.y == y

theorem link_iff {plan : Plan} {x y : Nat} :
    link plan x y ↔ ∃ row ∈ plan, row.x = x ∧ row.y = y := by simp [link]

-- Positions of the next instruction and of the end marker are in words.
def pcAt (b : Body) (i : Nat) : Option Nat :=
  if i == b.code.size then some b.size else b.code[i]?.map Op.pc

private structure EditSpan where
  x : Nat
  y : Nat
  left : Nat
  right : Nat
  part : Part

private def applyHint (a b : Body) (xs ys : Array Nat) (hint : Hint) :
    Option (EditSpan × Array Nat × Array Nat) := do
  let (start,i,j) := match hint with
    | .edit e => (e.start,e.start + e.rule.old.size,e.start + e.rule.new.size)
    | .guarded w _ => (w.start,w.left,w.right)
    | .terminal e => (e.start,e.start+3,e.start+1)
    | .identity e => (e.start,e.start+e.change.old.length,e.start+e.change.new.length)
    | .skip e => (e.start,e.start+e.change.old.length,e.start+e.change.new.length)
    | .read e => (e.start,e.start+e.change.old.length,e.start+e.output.length)
    | .observed e => (e.start,e.start+e.old.length,e.start+e.new.length)
  let x ← xs[start]?
  let y ← ys[start]?
  let u ← xs[i]?
  let v ← ys[j]?
  let stop ← pcAt a u
  let stop' ← pcAt b v
  let item ← match hint with
    | .terminal e => pure (EditSpan.mk x y u v (.terminal e.event))
    | .identity e => pure (EditSpan.mk x y u v (.identity e.change stop stop'))
    | .skip e => pure (EditSpan.mk x y u v (.skip e.change stop stop'))
    | .read e => do
      let first ← pcAt a (← xs[start + e.change.left.length]?)
      let second ← if e.direct then some stop' else pcAt b (← ys[start + e.change.right.length]?)
      pure (EditSpan.mk x y u v (.read e.change first second stop stop'))
    | .observed e => do
      let skip := if e.change.consumer.mark == .conditional then 1 else 0
      let first ← pcAt a (u-skip)
      let second ← pcAt b (v-skip)
      pure (EditSpan.mk x y u v (.observed e.change first second))
    | .guarded _ k => do
      let g ← Guard.graph a x u
      let h ← Guard.graph b y v
      pure (EditSpan.mk x y u v (.guard k g h stop stop'))
    | .edit e => do
      let l ← xs[start + (setup e.rule).size]?
      let r ← ys[start + (setup e.rule).size]?
      let load := (labels a).extract x l
      let full := match e.rule with
        | .exception _ n => Rule.exception load n
        | .number _ test => Rule.number load test
        | rule => rule
      pure (EditSpan.mk l r u v (.law (← pcAt a x) full stop stop'))
  guard (item.x < u && item.y < v)
  return (item, xs.extract 0 (start+1) ++ xs.extract i xs.size,
    ys.extract 0 (start+1) ++ ys.extract j ys.size)

-- Translate relative indices back into the original instruction
-- streams. A graph discovery may have reached unequal array indices.
def nextHint (args : List String) (p : Pool) (a b : Body) (i j : Nat) :
    Option (Point × Nat × Nat) := do
  let hint ← firstHint args p {a with code := a.code.extract i a.code.size}
    {b with code := b.code.extract j b.code.size}
  let xs := (Array.range (a.code.size+1)).extract i (a.code.size+1)
  let ys := (Array.range (b.code.size+1)).extract j (b.code.size+1)
  let (part,_,_) ← applyHint a b xs ys hint
  let t := Point.mk (← pcAt a part.x) (← pcAt b part.y) part.part
  return (t,← pcAt a part.left,← pcAt b part.right)

def schedule (a b : Body) (hints : List Hint) : Option Plan := do
  let mut xs := Array.range (a.code.size+1)
  let mut ys := Array.range (b.code.size+1)
  let mut parts := #[]
  for hint in hints do
    let (part,xs',ys') ← applyHint a b xs ys hint
    parts := parts.push part
    xs := xs'
    ys := ys'
  let mut plan := #[]
  let mut i := 0
  let mut j := 0
  let mut used := 0
  for _ in [:a.code.size] do
    if i == a.code.size then break
    let x := (← a.code[i]?).pc
    let y := (← b.code[j]?).pc
    if let some span := parts.find? (·.x == i) then
      guard (span.y == j)
      plan := plan.push (Point.mk x y span.part)
      used := used+1
      i := span.left
      j := span.right
    else
      plan := plan.push (Point.mk x y .same)
      i := i+1
      j := j+1
  guard (i == a.code.size && j == b.code.size && used == parts.size)
  return (plan.push ⟨a.size,b.size,.endPC⟩).toList

-- MRI's optional argument entry table holds little-endian VALUEs.
-- Always include the normal entry, even for methods without defaults.
def entries (b : Body) : List Nat := Id.run do
  let bytes := b.frame.optional
  if bytes.isEmpty then return [0]
  let mut pcs := #[]
  for i in [:bytes.size/8] do
    let mut pc := 0
    for j in [:8] do pc := pc + bytes[8*i+j]!.toNat * 256^j
    pcs := pcs.push pc
  return pcs.toList

-- Compare the ordered active rows, retaining each continuation PC.
def rowCheck (r : Links) : List Handler → List Handler → Bool
  | [],[] => true
  | x :: xs, y :: ys =>
    decide (x.child = y.child ∧ x.kind = y.kind ∧ x.sp = y.sp) &&
      r x.cont y.cont && rowCheck r xs ys
  | _,_ => false

theorem rows_ok {r : Links} {xs ys : List Handler} (ok : rowCheck r xs ys) :
    Rows r xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | contradiction | exact .nil
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .cons ⟨ok.1.1.1,ok.1.1.2.1,ok.1.1.2.2,ok.1.2⟩ (ih ok.2)

def protectedPCs (a b : Body) (plan : Plan) :=
  plan.all fun t => rowCheck (link plan) (active a t.x) (active b t.y)

theorem closed {a b : Body} {plan : Plan} (ok : protectedPCs a b plan) :
    Closed (link plan) a b := by
  intro x y h
  obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp h
  exact rows_ok (List.all_eq_true.mp ok t mem)

-- A row covers a half-open region in instruction PCs. Its end and
-- continuation may coincide. Compare boundaries even on inactive rows.
def tables (r : Links) : List Handler → List Handler → Bool
  | [],[] => true
  | x :: xs, y :: ys =>
    decide (x.child = y.child ∧ x.kind = y.kind ∧ x.sp = y.sp) &&
      [3,5,7,9,11,13].contains x.kind && r x.start y.start &&
      r x.stop y.stop && r x.cont y.cont && tables r xs ys
  | _,_ => false

-- Type, parameter flags, parameter size, leading/optional/post counts
-- and block position all precede the source identity in IBF metadata.
def signature (b : Body) := (b.frame.metadata.extract 0 7,b.frame.locals.size)

def frameUsing (a b : Body) (r : Links) : Bool :=
  let xs := entries a
  let ys := entries b
  r 0 0 && a.frame.optional.size % 8 == 0 && b.frame.optional.size % 8 == 0 &&
    xs.length == ys.length && (xs.zip ys).all (fun pair => r pair.1 pair.2) &&
    decide (signature a = signature b) &&
    match table a.frame.handlers.toList, table b.frame.handlers.toList with
    | some l,some k => tables r l k
    | _,_ => false

abbrev frameCheck (a b : Body) (plan : Plan) := frameUsing a b (link plan)

theorem inputs {a b : Body} {plan : Plan} (ok : frameCheck a b plan) :
    link plan 0 0 ∧ (entries a).length = (entries b).length ∧
      ∀ xy ∈ (entries a).zip (entries b), link plan xy.1 xy.2 := by
  simp only [frameCheck,frameUsing,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  exact ⟨ok.1.1.1.1.1.1,ok.1.1.1.2,ok.1.1.2⟩

theorem same_signature {a b : Body} {plan : Plan} (ok : frameCheck a b plan) :
    signature a = signature b := by
  simp only [frameCheck,frameUsing,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.2

end Site.Exec
