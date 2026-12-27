import BodyStack
import LocalStates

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

-- The same contracts as the straight-through body verifier. Their
-- permission and execution proofs are checked at the real PCs. No
-- locally certified interval may consume a projected jump.
structure Policy where
  mode : Nat
  args : List String
  pool : Pool

def exactOnly : Policy := ⟨mode,[],#[]⟩

def retained (l : Label) := l.opcode != "jump"

def families : Part → Nat
  | .law _ full .. => full.mode
  | .read c .. => c.filters.foldl (fun used u => used ||| u.flag) Reads.mode
  | .guard kind .. => kind
  | .skip c .. => c.used
  | .pick q .. => q.mode
  | .decision d .. => d.mode
  | .hoist .. => Reads.mode
  | .identity .. => Identity.mode
  | .observed c .. => c.used
  | _ => 0

def Chart.used (g : Chart) : Nat :=
  g.plan.foldl (fun used t => used ||| families t.part) mode

def slack : Part → Nat
  | .law _ full .. => full.slack
  | .read c .. => c.slack
  | .guard .. | .identity .. | .skip .. | .observed .. | .pick .. | .decision .. => 1
  | .hoist q => q.read.key.items.length
  | _ => 0

def stopsAt : Part → Option (Nat × Nat)
  | .hoist q => some (q.tree.x,q.tree.y)
  | .pick _ _ _ _ u v | .decision _ u v => some (u,v)
  | .law _ _ u v | .read _ _ _ u v | .identity _ u v | .guard _ _ _ u v | .skip _ u v => some (u,v)
  | .observed q i j =>
    let post := if q.consumer.mark == .conditional then 2 else 0
    some (i+post,j+post)
  | _ => none

def covers (after : Bool) (pc : Nat) (t : Point) :=
  let start := if after then t.y else t.x
  let second := match t.part with
    | .hoist q => q.tree.covers q.read (!after) pc
    | .decision d .. =>
      (d.cells (!after)).any (·.pc == pc) || d.paths.any fun path =>
        path.again.any fun (left,k) =>
          left != after && k - Replay.Chain.endPC 0 d.gate.extra ≤ pc && pc < k
    | _ => false
  start == pc || second || (start < pc && (stopsAt t.part).any fun pair =>
    decide (pc < if after then pair.2 else pair.1))

def validRow (d : Policy) (a b : Body) (g : Chart) (t : Point) : Bool :=
  if (stopsAt t.part).isSome then
    d.mode == 4096 && !g.extra.contains t.y && localOnly retained t.part &&
      checkPoint d.mode d.args d.pool a b (link g.plan) t
  else row a b g.extra (link g.plan) t

-- The only permitted stack-size difference comes from an actual
-- checked interval. Pure CFG relocation alone gets no allowance.
def layout (a b : Body) (room := 0) : Bool :=
  let x := a.frame.metadata[19]?.getD 0
  let y := b.frame.metadata[19]?.getD 0
  let equal := a.frame.metadata[16]? == b.frame.metadata[16]?
  let front := if equal then a.frame else (Caches.withCount a 0).frame
  let back := if equal then b.frame else (Caches.withCount b 0).frame
  let info := front.metadata.setIfInBounds 19 y
  (x == y || (x > 0 && y > 0 && x ≤ y+room && y ≤ x+room)) &&
    (equal || (Caches.derived a && Caches.derived b)) &&
    decide (a.outer = b.outer ∧
      {front with optional := b.frame.optional,handlers := b.frame.handlers,metadata := info} = back)

theorem changed_counts {a b : Body} {room : Nat} (ok : layout a b room)
    (diff : a.frame.metadata[16]? ≠ b.frame.metadata[16]?) : Caches.derived a ∧ Caches.derived b := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ok.1.2.resolve_left diff

-- Keep the stricter frame comparison available to all existing callers.
-- The file-level screen verifies the capture tables before any plan
-- relying on different assignment counts can be accepted.
def layoutFor (d : Policy) (a b : Body) (room : Nat) : Bool :=
  Reassignment.allowed d.args a b &&
    layout {a with frame := {a.frame with states := b.frame.states}} b room

def checkWith (d : Policy) (a b : Body) (g : Chart) : Bool :=
  layoutFor d a b (g.plan.foldl (fun n t => max n (slack t.part)) 0) &&
    !g.extra.isEmpty && frameCheck a b g.plan && protectedPCs a b g.plan &&
    a.code.all (fun op => g.plan.any (covers false op.pc)) &&
    b.code.all (fun op => g.plan.any (covers true op.pc)) &&
    g.extra.all (fun pc => g.plan.any (·.y == pc) &&
      ((fetch b pc).bind (forward b pc)).isSome) &&
    g.plan.all (validRow d a b g)

def check := checkWith exactOnly

private def roots (a b : Body) : Option Relation := do
  let left ← table a.frame.handlers.toList
  let right ← table b.frame.handlers.toList
  let boundaries := (left.zip right).flatMap fun (x,y) =>
    [(x.start,y.start),(x.stop,y.stop),(x.cont,y.cont)]
  return (0,0) :: (a.size,b.size) :: ((entries a).zip (entries b)) ++ boundaries

-- Discovery is untrusted. A common prefix may precede a proposed
-- local interval. Keep its two true entry PCs and rescan the suffix
-- after each join, split or checked interval.
-- A body-specific search may offer a non-linear interval with
-- several successors. Every proposal is validated independently.
abbrev Suggest := Op → Nat → Op → Nat → Option (Point × Relation)

-- MRI can leave a putnil after leave, or a putnil/pop/jump after
-- the entry jump of a loop. Keep these instructions too. Only try
-- exact rows in code order. Both validators still check coverage,
-- labels, edges and handlers at every row, including these.
def remaining (after : Bool) (b : Body) (plan : Plan) :=
  b.code.toList.filter fun op => !plan.any (covers after op.pc)

def extend (a b : Body) (plan : Plan) : Plan :=
  let left := remaining false a plan
  let right := remaining true b plan
  if left.length != right.length then plan
  else plan ++ (left.zip right).map fun (x,y) => ⟨x.pc,y.pc,.same⟩

theorem extend_exact {a b : Body} {plan : Plan} {row : Point}
    (found : row ∈ extend a b plan) (new : row ∉ plan) : row.part = .same := by
  simp only [extend] at found
  split at found
  · exact (new found).elim
  · obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp ((List.mem_append.mp found).resolve_left new)
    rfl

def traverse (d : Policy) (a b : Body) (offer : Suggest) : Option Chart := do
  let limit := max (a.frame.metadata[19]?.getD 0) (b.frame.metadata[19]?.getD 0)
  guard (layoutFor d a b (if d.mode == 4096 then limit else 0))
  let mut todo := (← roots a b).map fun (x,y) => (x,y,true)
  let mut plan := []
  let mut extra := []
  let mut seen : Std.HashSet (Nat × Nat) := ∅
  let mut spans : Std.HashMap (Nat × Nat) (Point × Nat × Nat) := ∅
  let byPC := fun (body : Body) =>
    Std.HashMap.ofList (body.code.toList.zipIdx.map fun (op,k) => (op.pc,(op,k)))
  let left := byPC a
  let right := byPC b
  for _ in [:todo.length + 2 * (a.code.size+1) * (b.code.size+1)] do
    let (i,j,scan) :: rest := todo | break
    todo := rest
    if seen.contains (i,j) then continue
    seen := seen.insert (i,j)
    if i == a.size && j == b.size then
      plan := Point.mk i j .endPC :: plan
      continue
    let (x,ix) ← left[i]?
    let (y,iy) ← right[j]?
    if let some (item,targets) := offer x ix y iy then
      plan := item :: plan
      todo := (targets.map fun (u,v) => (u,v,true)) ++ todo
      continue
    if x.label.opcode != "jump" && y.label.opcode == "jump" then
      let dst ← forward b j y
      unless extra.contains j do extra := j :: extra
      plan := Point.mk i j .same :: plan
      todo := (i,dst,true) :: todo
      continue
    if d.mode == 4096 && scan then
      if let some hint := nextHint d.args d.pool a b ix iy then
        spans := spans.insert (hint.1.x,hint.1.y) hint
    if let some (t,u,v) := spans[(i,j)]? then
      guard (stopsAt t.part == some (u,v))
      plan := t :: plan
      if let .observed q l k := t.part then
        if q.consumer.mark == .conditional then
          let dl ← (← left[l]?).1.dest
          let dk ← (← right[k]?).1.dest
          todo := (dl,dk,true) :: todo
      if let .read c l k _ _ := t.part then
        if !c.strong then
          let dl ← (← left[l]?).1.dest
          let dk ← (← right[k]?).1.dest
          todo := (dl,dk,true) :: todo
      todo := (u,v,true) :: todo
      continue
    guard (x.label = y.label)
    plan := Point.mk i j .same :: plan
    if let some u := x.dest then todo := (u,← y.dest,true) :: todo
    if !terminal x.label then todo := (nextPC x,nextPC y,x.dest.isSome) :: todo
  guard todo.isEmpty
  return ⟨extend a b plan.reverse,extra.reverse⟩

def proposeWith (d : Policy) (a b : Body) : Option Chart := do
  guard (b.code.any (fun op => op.label.opcode == "jump"))
  traverse d a b fun _ _ _ _ => none

def propose := proposeWith exactOnly

def discover (a b : Body) : Option Chart := do
  let g ← propose a b
  guard (check a b g)
  return g

end Site.Exec.Jumps
