import BodyStack

/-! Pair PCs by following both outcomes of every conditional branch.
    Several copies of a tail may match one shared copy. An extra
    right-hand jump needs an explicit, separately checked forward edge.
    No condition, other instruction or backwards edge can be skipped. -/
namespace Site.Exec.Jumps
open Flow

def mode := 67108864
def name := Catalog.forwardName
def enabled (args : List String) := args.contains name

structure Chart where
  plan : Plan
  extra : List Nat

def forward (b : Body) (pc : Nat) (op : Op) : Option Nat := do
  guard (op.pc == pc && decide (op.label = plain "jump"))
  let target ← op.dest
  guard (pc < target && target ≤ b.size)
  return target

def terminal (l : Label) :=
  l.operands.isEmpty && (l.opcode == "leave" || l.opcode == "jump")

-- Non-fallthrough instructions may still raise. Check the handlers
-- at the saved next PC even when that PC is never executed normally.
def matchOps (a b : Body) (r : Links) (x y : Op) :=
  supported x && supported y && decide (x.label = y.label) && targets r x.dest y.dest &&
    (r (nextPC x) (nextPC y) || (terminal x.label && (x.label.opcode != "jump" || x.dest.isSome) &&
      rowCheck r (active a (nextPC x)) (active b (nextPC y))))

def row (a b : Body) (extra : List Nat) (r : Links) (t : Point) : Bool :=
  match fetch a t.x, fetch b t.y with
  | none,none => !extra.contains t.y && t.x == a.size && t.y == b.size
  | some x,some y =>
    if extra.contains t.y then
      x.label.opcode != "jump" && (forward b t.y y).any (r t.x)
    else matchOps a b r x y
  | _,_ => false

-- Keep all other metadata (including maximum stack depth) exact.
-- Entries, ordered handler intervals and continuations are related
-- via frameCheck. Require coverage even for dead instructions.
def layout (a b : Body) :=
  decide (a.outer = b.outer ∧
    {a.frame with optional := b.frame.optional,handlers := b.frame.handlers} = b.frame)

def check (a b : Body) (g : Chart) :=
  layout a b && !g.extra.isEmpty && frameCheck a b g.plan && protectedPCs a b g.plan &&
    a.code.all (fun op => g.plan.any (·.x == op.pc)) &&
    b.code.all (fun op => g.plan.any (·.y == op.pc)) &&
    g.extra.all (fun pc => g.plan.any (·.y == pc) &&
      ((fetch b pc).bind (forward b pc)).isSome) &&
    g.plan.all (row a b g.extra (link g.plan))

private def roots (a b : Body) : Option Relation := do
  let left ← table a.frame.handlers.toList
  let right ← table b.frame.handlers.toList
  let boundaries := (left.zip right).flatMap fun (x,y) =>
    [(x.start,y.start),(x.stop,y.stop),(x.cont,y.cont)]
  return (0,0) :: (a.size,b.size) :: ((entries a).zip (entries b)) ++ boundaries

-- Discovery is untrusted. The acceptance path always re-reads both
-- bodies, including every branch and every suggested omitted jump.
def propose (a b : Body) : Option Chart := do
  guard (layout a b)
  let mut todo ← roots a b
  let mut plan := []
  let mut extra := []
  let mut seen : Std.HashSet (Nat × Nat) := ∅
  let left := Std.HashMap.ofList (a.code.toList.map (fun op => (op.pc,op)))
  let right := Std.HashMap.ofList (b.code.toList.map (fun op => (op.pc,op)))
  for _ in [:todo.length + 2 * (a.code.size+1) * (b.code.size+1)] do
    let (i,j) :: rest := todo | break
    todo := rest
    if seen.contains (i,j) then continue
    seen := seen.insert (i,j)
    let last := i == a.size && j == b.size
    plan := Point.mk i j (if last then .endPC else .same) :: plan
    if last then continue
    let x ← left[i]?
    let y ← right[j]?
    if x.label.opcode != "jump" && y.label.opcode == "jump" then
      let dst ← forward b j y
      unless extra.contains j do extra := j :: extra
      todo := (i,dst) :: todo
      continue
    guard (x.label = y.label)
    if let some u := x.dest then todo := (u,← y.dest) :: todo
    if !terminal x.label then todo := (nextPC x,nextPC y) :: todo
  guard todo.isEmpty
  return ⟨plan.reverse,extra.reverse⟩

def discover (a b : Body) : Option Chart := do
  let g ← propose a b
  guard (check a b g)
  return g

end Site.Exec.Jumps
