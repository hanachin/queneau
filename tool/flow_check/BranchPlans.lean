import BranchReturn

/-! Propose and recheck intervals in the actual bodies. Each retained
    instruction and external entry must still have a linked partner.
    A skipped fallback can contain arbitrary code. No ordinary incoming
    edge or handler is allowed to land inside it. -/
namespace Site.Exec.Elision
open Flow Jumps

def fork : Part → Bool
  | .skip c .. => takenShape c
  | _ => false

def position (a : Body) (p : Nat) :=
  if (fetch a p).any fun op => decide (op.label = plain "dup") then p+1 else p

def marker (a : Body) (left : Bool) (t : Point) : Option Nat := do
  let .skip c .. := t.part | none
  guard (takenShape c && selected c == left)
  return position a (nextPC (retainedAt c (if left then t.x else t.y)))

def marks (a : Body) (left : Bool) (w : Plan) := w.filterMap (marker a left)

def isTest (a : Body) (pc : Nat) :=
  (fetch a pc).any fun op =>
    decide (op.label = plain "branchif") && op.dest.any fun target => pc+2 < target && target < a.size

def visible (l : Label) := l.opcode != "branchif"

def ordinary (d : Policy) (a b : Body) (ma mb : List Nat) (r : Links) (t : Point) :=
  !ma.contains t.x && !mb.contains t.y && localOnly visible t.part &&
    checkPoint d.mode d.args d.pool a b r t

def row (d : Policy) (a b : Body) (ma mb : List Nat) (r : Links) (t : Point) : Bool :=
  if fork t.part then
    match t.part with
    | .skip c u v => checkCall d.args d.pool a b ma mb r t.x t.y u v c
    | _ => false
  else ordinary d a b ma mb r t

def separate (w : Plan) (t : Point) : Bool :=
  if fork t.part then
    (stopsAt t.part).any fun (u,v) =>
      w.all fun q => (q.x ≤ t.x || u ≤ q.x) && (q.y ≤ t.y || v ≤ q.y)
  else true

def check (d : Policy) (a b : Body) (w : Plan) (ma mb : List Nat) :=
  d.mode == 4096 && enabled d.args && w.any (fork ·.part) &&
  layout a b (w.foldl (fun n t => max n (slack t.part)) 0) &&
  frameCheck a b w && protectedPCs a b w && w.all (separate w) &&
  a.code.all (fun op => w.any (covers false op.pc)) &&
  b.code.all (fun op => w.any (covers true op.pc)) &&
  decide (ma = marks a true w ∧ mb = marks b false w) &&
  ma.all (isTest a) && mb.all (isTest b) && w.all (row d a b ma mb (link w))

private def premise (args : List String) (p : Pool) (op : Label) : Option (String × Bool) := do
  if args.contains "string-conversion" && StringConversion.conversion p op then
    return ("to_s",true)
  let (key,_) ← (args.filterMap ReturnLaw.parse).find? fun (key,r) =>
    decide (r = .truthy) && ReturnLaw.matchesCall p key op
  return (key,false)

private def testEnd (a : Body) (pc : Nat) : Option (Bool × Nat) := do
  let atPC := position a pc
  guard (isTest a atPC)
  return (atPC != pc,← (← fetch a atPC).dest)

private def replace (d : Policy) (a b : Body) (x y : Op) : Option (Point × Nat × Nat) := do
  guard (x.label = y.label)
  let first := nextPC x
  let second := nextPC y
  let (key,conv) ← premise d.args d.pool x.label
  let (left,u,v) ← match testEnd a first,testEnd b second with
    | some (keep,dst),none => some (true,dst,if keep then second else second+1)
    | none,some (keep,dst) => some (false,if keep then first else first+1,dst)
    | _,_ => none
  let c : Fallthrough.Change := ⟨x.label,key,.truthy,if left then [.ifTrue] else [],
    if left then [] else [.ifTrue],conv⟩
  return (⟨x.pc,y.pc,.skip c u v⟩,u,v)

-- Search hints need not be trusted. A suffix can also contain a
-- straight-line contract. Revalidate it in the complete streams.
def discover (d : Policy) (a b : Body) : Option Plan := do
  guard (a.code.any (·.label.opcode == "branchif") || b.code.any (·.label.opcode == "branchif"))
  let indices := fun (body : Body) =>
    Std.HashMap.ofList (body.code.toList.zipIdx.map fun (op,k) => (op.pc,(op,k)))
  let source := indices a
  let target := indices b
  let mut plan := #[]
  let mut i := 0
  let mut j := 0
  let mut scan := true
  let mut hint := none
  for _ in [:a.code.size+1] do
    if i == a.size then break
    let (x,ix) ← source[i]?
    let (y,iy) ← target[j]?
    if let some (t,u,v) := replace d a b x y then
      plan := plan.push t
      i := u
      j := v
      scan := true
      continue
    if scan then
      hint := nextHint d.args d.pool a b ix iy
      scan := false
    if let some (t,u,v) := hint then
      if t.x == i && t.y == j then
        plan := plan.push t
        i := u
        j := v
        scan := true
        continue
    guard (x.label = y.label)
    plan := plan.push ⟨i,j,.same⟩
    i := nextPC x
    j := nextPC y
  guard (i == a.size && j == b.size)
  return (plan.push ⟨i,j,.endPC⟩).toList

end Site.Exec.Elision
