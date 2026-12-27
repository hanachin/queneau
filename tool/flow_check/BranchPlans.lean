import HoistSearch

/-! Propose and recheck intervals in the actual bodies. Each retained
    instruction and external entry must still have a linked partner.
    A skipped fallback can contain arbitrary code. No ordinary incoming
    edge or handler is allowed to land inside it. -/
namespace Site.Exec.Elision
open Flow Jumps

def fork : Part → Bool
  | .pick .. | .decision .. | .hoist .. => true
  | .skip c .. => takenShape c
  | _ => false

def position (a : Body) (p : Nat) :=
  if (fetch a p).any fun op => decide (op.label = plain "dup") then p+1 else p

-- The trace mask includes paired polls with different incoming
-- stacks. Only the unpaired sites have a silence obligation.
def marker (a : Body) (left : Bool) (t : Point) : Option Nat := do
  match t.part with
  | .skip c .. =>
    guard (takenShape c && selected c == left)
    return position a (nextPC (retainedAt c (if left then t.x else t.y)))
  | .pick _ i j .. => return if left then i else j+1
  | _ => none

def aligned (left : Bool) (t : Point) : Option Nat := do
  let .pick _ _ j k u _ := t.part | none
  guard (k != u)
  return if left then k else j+1

def pathMarks (left : Bool) (t : Point) : List Nat :=
  match t.part with
  | .hoist q => q.tree.polls left
  | .decision d .. => d.polls left
  | _ => []

def pathPolls (left : Bool) (t : Point) : List Nat :=
  match t.part with
  -- A suspended read never introduces or removes a conditional poll.
  -- Delivery is paired with the other side, including exceptional exit.
  | .decision d .. => d.takenPolls left
  | _ => []

def marks (a : Body) (left : Bool) (w : Plan) :=
  (w.flatMap fun t => (marker a left t).toList ++ pathMarks left t ++ (if left then
    (aligned left t).toList else [])).eraseDups

-- A jump between two retained effects is outside a decision
-- interval. It may be present on either side. A paired jump in a
-- choice already has a partner and must keep its interrupt semantics.
def shifts (a b : Body) (x y : Nat) :=
  ((fetch a x).bind (forward a x)).isSome &&
    (fetch b y).any fun op => op.label.opcode != "jump"

def extraPC (a b : Body) (left : Bool) (t : Point) : Option Nat := do
  let .same := t.part | none
  if left then
    guard (shifts a b t.x t.y)
    return t.x
  guard (shifts b a t.y t.x)
  return t.y

-- A test used by the nil path may also follow the ordinary send.
-- Mark its partner too. The ordinary row still needs a proof for
-- both outcomes, with unrestricted interrupt delivery.
def cutMarks (a b : Body) (left : Bool) (w : Plan) :=
  let before := marks a true w
  let after := marks b false w
  let partners := w.filterMap fun t => do
    let .same := t.part | none
    guard (if left then after.contains t.y else before.contains t.x)
    guard (isTest a t.x && isTest b t.y)
    return if left then t.x else t.y
  ((if left then before else after) ++ partners ++ w.filterMap (extraPC a b left)).eraseDups

def single (a : Body) (left : Bool) (t : Point) : Option Nat := do
  guard (left || (aligned left t).isNone)
  marker a left t

def due (a : Body) (left : Bool) (w : Plan) (mask : List Nat) :=
  let owed := w.filterMap (single a left) ++ w.flatMap (pathPolls left)
  let unmatched := mask.filter fun pc =>
    !isTest a pc && !(left && w.any fun t => aligned true t == some pc)
  if left then (owed ++ unmatched).eraseDups
  else unmatched ++ (owed.filter fun pc => !unmatched.contains pc).eraseDups

def leftMark (a : Body) (pc : Nat) :=
  isTest a pc || ((fetch a pc).bind (forward a pc)).isSome

def rightMark (args : List String) (b : Body) (pc : Nat) :=
  leftMark b pc && (Jumps.enabled args || isTest b pc)

def forwardRow (a : Body) (mask owed : List Nat) (x : Nat) (next : Nat → Bool) :=
  mask.contains x && owed.contains x && ((fetch a x).bind (forward a x)).any next

def redirect (d : Policy) (a b : Body) (ma mb da db : List Nat) (r : Links) (t : Point) :=
  match t.part with
  | .same => Jumps.enabled d.args &&
    ((shifts a b t.x t.y && forwardRow a ma da t.x (fun k => r k t.y)) ||
     (shifts b a t.y t.x && forwardRow b mb db t.y (r t.x)))
  | _ => false

-- A certified local interval may contain a conditional instruction
-- of its own. Exclude labels that actually occur at projected PCs,
-- including those projected on the other side of the comparison.
def unmarked (a : Body) (mask : List Nat) (op : Label) :=
  mask.all fun pc => (fetch a pc).all (fun x => x.label != op)

def kept (a b : Body) (ma mb : List Nat) (op : Label) :=
  unmarked a ma op && unmarked b mb op

-- These intervals have a proof that even the intermediate history
-- stays unchanged. No syntactic comparison against other labels is needed.
def preservesLog : Part → Bool
  | .skip .. => true
  | _ => false

def ordinary (d : Policy) (a b : Body) (ma mb : List Nat) (r : Links) (t : Point) :=
  !ma.contains t.x && !mb.contains t.y &&
    (localOnly (kept a b ma mb) t.part || preservesLog t.part) &&
    (checkPoint d.mode d.args d.pool a b r t ||
      ((match t.part with | .same => true | _ => false) && Jumps.row a b [] r t))

def row (d : Policy) (a b : Body) (ma mb da db : List Nat) (r : Links) (t : Point) : Bool :=
  if fork t.part then
    match t.part with
    | .skip c u v => checkCall d.args d.pool a b ma mb da db r t.x t.y u v c
    | .pick q i j k u v => localOnly visible t.part &&
        Choice.check d.args d.pool a b ma mb da db r t.x t.y i j k u v q
    | .decision c i j => localOnly visible t.part &&
        Decision.check d.args d.pool a b ma mb da db r t.x t.y i j c
    | .hoist q => localOnly visible t.part &&
        Hoist.check d.args d.pool a b ma mb r t.x t.y q
    | _ => false
  else ordinary d a b ma mb r t ||
    ((match t.part with | .same => true | _ => false) && Decision.Joint.parallel a b ma mb r t.x t.y) ||
    redirect d a b ma mb da db r t

def separate (w : Plan) (t : Point) : Bool :=
  if fork t.part then
    (stopsAt t.part).any fun (u,v) =>
      w.all fun q => (q.x ≤ t.x || u ≤ q.x) && (q.y ≤ t.y || v ≤ q.y)
  else true

def pointOnly (t : Point) := match t.part with
  | .same | .endPC => true
  | _ => false

-- A forward jump may be removed, added, or moved across an effect.
-- The dedicated forward-jumps mode has no authority to change a test
-- or to use another law. The combined mode can compose both families.
def route (d : Policy) (a b : Body) (w : Plan) (ma mb : List Nat) :=
  if w.any (fork ·.part) then d.mode == 4096 && enabled d.args
  else
    (d.mode == 4096 || (d.mode == Jumps.mode && w.all pointOnly)) &&
    Jumps.enabled d.args && !ma.isEmpty && !ma.any (isTest a) && !mb.any (isTest b)

theorem forwardOnly {d : Policy} {a b : Body} {w : Plan} {ma mb : List Nat}
    (ok : route d a b w ma mb) (direct : d.mode = Jumps.mode) :
    Jumps.enabled d.args ∧ (∀ t ∈ w, pointOnly t) ∧
      (∀ pc ∈ ma, isTest a pc = false) ∧ ∀ pc ∈ mb, isTest b pc = false := by
  unfold route at ok
  split at ok
  · simp [direct,Jumps.mode] at ok
  · simp [direct,Jumps.mode] at ok
    exact ⟨ok.1.1.1.2,ok.1.1.1.1,ok.1.2,ok.2⟩

def check (d : Policy) (a b : Body) (w : Plan) (ma mb : List Nat) :=
  route d a b w ma mb &&
  layoutFor d a b (w.foldl (fun n t => max n (slack t.part)) 0) &&
  frameCheck a b w && protectedPCs a b w && w.all (separate w) &&
  a.code.all (fun op => w.any (covers false op.pc)) &&
  b.code.all (fun op => w.any (covers true op.pc)) &&
  decide (ma = cutMarks a b true w ∧ mb = cutMarks a b false w) &&
  ma.all (leftMark a) && mb.all (rightMark d.args b) &&
  w.all (row d a b ma mb (due a true w ma) (due b false w mb) (link w))

private def premise (args : List String) (p : Pool) (op : Label) : Option (String × Bool) := do
  if args.contains "string-conversion" && StringConversion.conversion p op then
    return ("to_s",true)
  let (key,_) ← (args.filterMap ReturnLaw.parse).find? fun (key,r) =>
    decide (r = .truthy) && ReturnLaw.matchesCall p key op
  return (key,false)

private def testEnd (a : Body) (pc : Nat) : Option (Bool × Nat) := do
  let atPC := position a pc
  guard (isTest a atPC && decide ((← fetch a atPC).label = plain "branchif"))
  return (atPC != pc,← (← fetch a atPC).dest)

private def replace (d : Policy) (a b : Body) (x y : Op) : Option (Point × Nat × Nat) := do
  guard (x.label == y.label && Decision.call x.label)
  let first := nextPC x
  let second := nextPC y
  let (left,u,v) ← match testEnd a first,testEnd b second with
    | some (keep,dst),none => some (true,dst,if keep then second else second+1)
    | none,some (keep,dst) => some (false,if keep then first else first+1,dst)
    | _,_ => none
  let (key,conv) ← premise d.args d.pool x.label
  let c : Fallthrough.Change := ⟨x.label,key,.truthy,if left then [.ifTrue] else [],
    if left then [] else [.ifTrue],conv⟩
  return (⟨x.pc,y.pc,.skip c u v⟩,u,v)

-- Work backwards from each branchunless, but never past a
-- previous transfer. Only a straight read whose actual second use
-- begins immediately after the test can supply the restored value.
private def index (a : Body) : Std.HashMap Nat Nat := Id.run do
  let mut out := ∅
  let mut stop := none
  for n in [:a.code.size] do
    let ix := a.code.size-1-n
    let some op := a.code[ix]? | continue
    if op.dest.isSome || terminal op.label then
      stop := if op.label.opcode == "branchunless" then some ix else none
    else if let some limit := stop then
      out := out.insert ix limit
  return out

private def pick (d : Policy) (a b : Body) (testsAt : Std.HashMap Nat Nat) :
    Suggest := fun x ix y iy => do
  let test ← testsAt[ix]?
  let count := test - ix
  let i ← a.code[test]?
  let j ← b.code[iy+count]?
  guard (decide (j.label = plain "dup"))
  let after ← b.code[iy+count+1]?
  guard (decide (after.label = plain "branchif"))
  let again ← a.code[test+1]?
  let ending ← a.code[test+1+count]?
  let receiver := Reads.input x.label again.label
  let calls := ((a.code.extract (ix+1) test).map Op.label).toList
  let q : Reads.Receiver := ⟨receiver,calls⟩
  guard ((Repeat.required d.args d.pool a q).isSome)
  guard (Reads.matchesAt a (test+1) (Repeat.again q) && Reads.matchesAt b iy (Repeat.first q))
  let k := ending.pc
  let (u,whereTo) ← if ending.label.opcode == "jump" then
    some (nextPC ending,← forward a k ending)
    else some (k,k)
  let part := Part.pick (.read q) i.pc j.pc k u (j.pc+4)
  return (⟨x.pc,y.pc,part⟩,[(whereTo,← after.dest),(← i.dest,j.pc+4)])

private def constantArm (d : Policy) (a b : Body) : Suggest := fun x ix y iy => do
  let src ← Decision.source d a ix
  let test := ix+src.code.length
  let i ← a.code[test]?
  let j ← b.code[iy+src.code.length]?
  guard (decide (i.label = plain "branchunless" ∧ j.label = plain "dup"))
  guard (Reads.matchesAt b iy src.code)
  let after ← b.code[iy+src.code.length+1]?
  guard (decide (after.label = plain "branchif"))
  let load ← a.code[test+1]?
  let q := Answer.Rebuild.literal src load.label
  guard (q.required d.args d.pool a).isSome
  let ending ← a.code[test+2]?
  let k := ending.pc
  let (u,whereTo) ← if ending.label.opcode == "jump" then
    some (nextPC ending,← forward a k ending)
    else some (k,k)
  let part := Part.pick q i.pc j.pc k u (j.pc+4)
  return (⟨x.pc,y.pc,part⟩,[(whereTo,← after.dest),(← i.dest,j.pc+4)])

def discover (d : Policy) (a b : Body) : Option Plan := do
  guard (a.code.any (fun x => tests x.label || x.label.opcode == "jump") ||
    b.code.any (fun x => tests x.label || x.label.opcode == "jump"))
  let offer := pick d a b (index a)
  let chart ← Jumps.traverse d a b fun x ix y iy => do
    if Jumps.enabled d.args && x.label.opcode == "jump" && y.label.opcode != "jump" then
      return (⟨x.pc,y.pc,.same⟩,[(← forward a x.pc x,y.pc)])
    if Jumps.enabled d.args && y.label.opcode == "jump" && x.label.opcode != "jump" then
      return (⟨x.pc,y.pc,.same⟩,[(x.pc,← forward b y.pc y)])
    guard (d.mode == 4096 && enabled d.args)
    if let some arm := constantArm d a b x ix y iy then return arm
    if let some choice := offer x ix y iy then return choice
    if let some (t,u,v) := replace d a b x y then return (t,[(u,v)])
    (Decision.offer d a b x ix y iy).orElse fun _ => Hoist.offer d a b x ix y iy
  guard chart.extra.isEmpty
  return chart.plan

end Site.Exec.Elision
