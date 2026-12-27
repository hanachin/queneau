import DecisionSite

/-! Untrusted short-circuit search. Stop at an ordinary effect or a
    backwards edge. Propose the first pair of equal stacks with a
    common continuation. The checked table justifies every input. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Jumps Elision

-- Only a send or the putnil prefix of a binary nil comparison can
-- produce an Input here. Avoid parsing the full list of assumptions
-- for every ordinary instruction in a branch-heavy body.
def call (l : Label) := l.opcode == "send" || l.opcode == "opt_send_without_block"

private def possible (a : Body) (ix : Nat) (l : Label) : Bool := Id.run do
  unless call l || l == plain "putnil" do return false
  let look := if call l then 1 else 2
  let some next := a.code[ix+look]? | return false
  return tests next.label || next.label == plain "dup"

def source (d : Policy) (a : Body) (ix : Nat) : Option Answer.Source := do
  let op ← a.code[ix]?
  guard (possible a ix op.label)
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
    | "branchif" | "branchunless" | "branchnil" => do
      guard (isTest a pc)
      let kind ← [Predicate.Jump.ifTrue,.ifFalse,.ifNil].find? fun k => k.name == op.label.opcode
      return .test kind (← op.dest)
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

-- Follow only the edge retaining the value. The fallthrough pop
-- ends its lifetime. A series of common tests can otherwise lead
-- to a second entry with no information about the incoming value.
private def sharedStart (a b : Body) (i j : Nat) : Bool := Id.run do
  let mut u := i
  let mut v := j
  for _ in [:min a.code.size b.code.size] do
    let some x := fetch a (u+1) | return false
    let some y := fetch b (v+1) | return false
    unless tests x.label && x.label == y.label do return false
    let some l := x.dest.bind (fetch a) | return false
    let some r := y.dest.bind (fetch b) | return false
    if tests l.label && l.label != r.label then return true
    unless l.label == plain "dup" && l.label == r.label && u < l.pc && v < r.pc do return false
    u := l.pc
    v := r.pc
  return false

private def stable (a b : Body) (l r : Trail) :=
  l.ending.stack == r.ending.stack && l.next == r.next &&
  !(l.next == plain "dup" && sharedStart a b l.ending.pc r.ending.pc) &&
  !(tests l.next && sharedStart a b (l.ending.pc-1) (r.ending.pc-1))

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
    if let some r := ys.find? (stable a b l) then
      return (⟨t,l.cells.reverse,r.cells.reverse⟩,l.ending.pc,r.ending.pc)
  none

private def rawStart (l : Label) :=
  l == plain "dup" || l == Predicate.Unary.negate.call

-- A conditional with one shared tail can change which arm is laid
-- out first. Compare both outgoing edges for every input, even for
-- unlike tests such as branchnil and branchunless. In particular
-- there is no assumption that opposite-looking tests are complements.
private def crossed (l r : Label) := tests l && tests r && l != r

private def attempt (d : Policy) (a b : Body) (x : Op) (ix : Nat) (y : Op) (iy : Nat)
    (g : Input) : Option (Point × Relation) := do
  let n := g.code.length
  let old ← a.code[ix+n]?
  let new ← b.code[iy+n]?
  let changed := g == .any && crossed old.label new.label
  if g == .any then guard (rawStart new.label || changed)
  let shared := old.label == new.label
  if shared then
    guard (new.label == plain "dup" && sharedStart a b old.pc new.pc)
  else guard (changed || (tests old.label && !tests new.label))
  guard (Reads.matchesAt a ix g.code && Reads.matchesAt b iy g.code)
  -- All inputs can continue without a return contract. Retain the
  -- first shared instruction explicitly so a competing hint cannot
  -- discard the false arm on the strength of an optional truthy rule.
  if g != .any && rawStart new.label &&
      all.all (fun t => (route d a b old.pc new.pc shared false t).isSome) then
    return (⟨x.pc,y.pc,.same⟩,[(nextPC x,nextPC y)])
  let hits ← g.cases.mapM (route d a b old.pc new.pc shared (g != .any && !shared))
  let cut : Cut := ⟨g,hits.map Prod.fst⟩
  return (⟨x.pc,y.pc,.decision cut old.pc new.pc⟩,(hits.map Prod.snd).eraseDups)

def offer (d : Policy) (a b : Body) : Suggest := fun x ix y iy => do
  if rawStart y.label || crossed x.label y.label then
    if let some hit := attempt d a b x ix y iy .any then return hit
  guard (x.label == y.label && possible a ix x.label)
  let (partialPosts,strong) := (d.args.filterMap ReturnLaw.parse).partition fun x => x.2 != .truthy
  if let some pair := (partialPosts ++ strong).findSome? fun (key,post) =>
      if ReturnLaw.matchesCall d.pool key x.label then
        attempt d a b x ix y iy (.call x.label key post)
      else none then return pair
  attempt d a b x ix y iy (.boolean (← source d a ix))

end Site.Exec.Decision
