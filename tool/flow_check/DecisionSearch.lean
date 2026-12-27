import DecisionSite

/-! Untrusted short-circuit search. Stop at an ordinary effect or a
    backwards edge. Propose the first pair of equal stacks with a
    common continuation. The checked table justifies every input. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Jumps Elision

def source (d : Policy) (a : Body) (ix : Nat) : Option Answer.Source := do
  let op ← a.code[ix]?
  if let some key := d.args.findSome? (fun arg => match arg.splitOn ":" with
    | ["boolean",n] => if ReturnLaw.matchesCall d.pool n op.label then some n else none
    | _ => none) then return .send op.label key
  let heads : List Predicate.Unary := [.negate,.nilTest,.eqNil,.neNil,.caseNil]
  return .operator (← heads.find? fun u => (Answer.Source.operator u).allowed d.args d.pool &&
    Reads.matchesAt a ix u.code)

private def decodeAction (d : Policy) (a : Body) (pc : Nat) (op : Op) : Option Action := do
  match op.label.opcode with
    | "dup" => some Action.dup
    | "pop" => some .pop
    | "branchif" | "branchunless" => do
      guard (isTest a pc)
      return .test (op.label.opcode == "branchif") (← op.dest)
    | "jump" => do
      guard (Jumps.enabled d.args)
      return .jump (← forward a pc op)
    | _ => do
      if op.label = Predicate.Unary.negate.call then
        guard ((Answer.Source.operator .negate).allowed d.args d.pool)
        return .negate
      let tok := classify (← Methods.constant d.pool op.label)
      guard (tok != .other)
      return .literal op.label tok

private def decode (d : Policy) (a : Body) (pc : Nat) : Option Cell := do
  let op ← fetch a pc
  let act ← decodeAction d a pc op
  let c : Cell := ⟨pc,act⟩
  guard (c.op = op)
  return c

private structure Trail where
  ending : Spot
  cells : List Cell
  next : Label

private def options (d : Policy) (a : Body) (pc : Nat) (input : Token) (shared : Bool) : List Trail :=
  Id.run do
    let mut choices := []
    let mut log := []
    let mut z : Spot := ⟨pc,[input]⟩
    for ix in [:a.code.size] do
      let some c := decode d a z.pc | break
      let some next := c.move z.stack | break
      unless z.pc < next.pc do break
      let some op := fetch a next.pc | break
      z := next
      log := c::log
      if !shared || ix > 0 then
        choices := Trail.mk z log op.label :: choices
    return choices.reverse

private def route (d : Policy) (a b : Body) (i j : Nat) (shared stay : Bool) (t : Token) :
    Option (Path × Nat × Nat) := do
  let trails := options d b j t shared
  let ys ← if stay then do
      let head ← fetch b j
      let zero := Trail.mk ⟨j,[t]⟩ [] head.label
      -- A second dup may start an assignment at the join. Prefer
      -- consuming the short circuit to linking those two dup labels.
      if head.label == plain "dup" && (fetch b (j+1)).any (tests ·.label) then
        pure (trails ++ [zero])
      else pure (zero :: trails)
    else pure trails
  for l in options d a i t shared do
    if let some r := ys.find? fun r => l.ending.stack == r.ending.stack && l.next == r.next then
      return (⟨t,l.cells.reverse,r.cells.reverse⟩,l.ending.pc,r.ending.pc)
  none

-- A merged condition can arrive via a shared short circuit. In that
-- case keep the tested value along the taken edge until both sides
-- either discard it or agree on the result. Do not project an
-- unrelated common branch.
private def sharedStart (a b : Body) (i j : Nat) : Bool := Id.run do
  let some x := fetch a (i+1) | return false
  let some y := fetch b (j+1) | return false
  unless tests x.label && x.label == y.label do return false
  let some l := x.dest.bind (fetch a) | return false
  let some r := y.dest.bind (fetch b) | return false
  return tests l.label && l.label != r.label

private def rawStart (l : Label) :=
  l == plain "dup" || l == Predicate.Unary.negate.call

private def attempt (d : Policy) (a b : Body) (x : Op) (ix : Nat) (y : Op) (iy : Nat)
    (g : Input) : Option (Point × Relation) := do
  let n := g.code.length
  let old ← a.code[ix+n]?
  let new ← b.code[iy+n]?
  if g == .any then guard (rawStart new.label)
  let shared := old.label == new.label
  if shared then
    guard (new.label == plain "dup" && sharedStart a b old.pc new.pc)
  else guard (tests old.label && !tests new.label)
  guard (Reads.matchesAt a ix g.code && Reads.matchesAt b iy g.code)
  -- If the result is irrelevant, a later visit can check the branch
  -- with all four tokens. Retain the producer as an ordinary call.
  if g != .any && rawStart new.label &&
      all.all (fun t => (route d a b old.pc new.pc shared false t).isSome) then none
  let hits ← g.cases.mapM (route d a b old.pc new.pc shared (g != .any && !shared))
  let cut : Cut := ⟨g,hits.map Prod.fst⟩
  return (⟨x.pc,y.pc,.decision cut old.pc new.pc⟩,(hits.map Prod.snd).eraseDups)

def offer (d : Policy) (a b : Body) : Suggest := fun x ix y iy => do
  if rawStart y.label then
    if let some hit := attempt d a b x ix y iy .any then return hit
  guard (x.label == y.label)
  let (partialPosts,strong) := (d.args.filterMap ReturnLaw.parse).partition fun x => x.2 != .truthy
  if let some pair := (partialPosts ++ strong).findSome? fun (key,post) =>
      if ReturnLaw.matchesCall d.pool key x.label then
        attempt d a b x ix y iy (.call x.label key post)
      else none then return pair
  attempt d a b x ix y iy (.boolean (← source d a ix))

end Site.Exec.Decision
