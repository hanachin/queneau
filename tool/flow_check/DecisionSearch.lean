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
      if call op.label then
        let ops : List Predicate.Unary := [.negate,.nilTest,.eqNil,.neNil,.caseNil]
        let u ← ops.find? (·.call == op.label)
        guard ((Answer.Source.operator u).allowed d.args d.pool)
        return .predicate u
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
      return (⟨t,l.cells.reverse,r.cells.reverse,none,none⟩,l.ending.pc,r.ending.pc)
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

-- The producer and ordinary send are retained. Only the nil arm
-- needs a contract. Stopping at the call for every other receiver
-- leaves it to the ordinary frame/exception checks, including false.
private def loadAt (a : Body) (i : Nat) : Option Load := do
  match (← a.code[i]?).label with
  | ⟨"getlocal_WC_0",e,[.word n]⟩ => some (.localSlot n e)
  | ⟨"dup",0,[]⟩ => do
    let ⟨"setlocal_WC_0",e,[.word n]⟩ := (← a.code[i+1]?).label | none
    return .save n e
  | _ => none

private def sendAt (d : Policy) (b : Body) (i : Nat) : Option (List Cell × NilCall × Nat) := do
  let head ← b.code[i]?
  let (input,arg,j) ← match head.label with
    | ⟨"putobject",_,[.word id]⟩ => do
      let key ← ReturnLaw.method d.pool id
      pure ([Cell.mk head.pc (.literal head.label (.symbol id))],some (id,key),i+1)
    | _ => pure ([],none,i)
  let op ← b.code[j]?
  let ⟨"send",0,[.call (mid+1) 16 _ [],.word 0]⟩ := op.label | none
  let fn ← ReturnLaw.method d.pool mid
  let q ← ([none,some false,some true].map fun res => NilCall.mk mid fn arg res).find? fun q =>
    q.label == op.label && q.legal d.args d.pool
  return (input ++ [⟨op.pc,.onNil q⟩],q,nextPC op)

private def beyond (d : Policy) (a : Body) (pc : Nat) (v : Token) : List Trail :=
  match fetch a pc with
  | none => []
  | some op => ⟨⟨pc,[v]⟩,[],op.label⟩ :: options d a pc v false

private def syncAt (l r : Trail) : Option Joint := do
  guard (l.next == r.next && tests l.next)
  let kind ← [Predicate.Jump.ifTrue,.ifFalse,.ifNil].find? (·.name == l.next.opcode)
  guard (Joint.compatible kind l.ending.stack r.ending.stack)
  return ⟨kind,l.ending.pc,r.ending.pc⟩

-- A caller which consumes the value can sometimes tolerate a
-- different result. Prefer a synchronized exit to masking both
-- polls separately. Never fall back to matching truthiness at leave.
private def nilExit (d : Policy) (a b : Body) (i j : Nat) (result : Token)
    (left right : List Cell) : Option (Path × Nat × Nat) := do
  let ys := beyond d b j result
  for l in beyond d a i .nil do
    for r in ys do
      let joint := if stable a b l r then none else syncAt l r
      if joint.isSome || stable a b l r then
        let path : Path := ⟨.nil,left ++ l.cells.reverse,right ++ r.cells.reverse,joint,none⟩
        return (path,l.ending.pc,r.ending.pc)
  none

private def Path.flip (t : Path) : Path :=
  ⟨t.input,t.right,t.left,t.joint.map fun z => ⟨z.kind,z.y,z.x⟩,
    t.again.map fun (left,k) => (!left,k)⟩

private def optional (d : Policy) (a b : Body) (ix iy : Nat) (g : Input) (swap : Bool) :
    Option (Point × Relation) := do
  let u := ix + g.code.length
  let v := iy + g.code.length
  let head ← a.code[u]?
  let here ← b.code[v]?
  guard (head.label == plain "dup" && here.label != head.label)
  let test ← a.code[u+1]?
  guard (test.label == plain "branchnil")
  let dst ← test.dest
  let (newCall,send,after) ← sendAt d b v
  let (oldCall,old,stop) ← sendAt d a (u+2)
  guard (old == send && stop == dst)
  let cuts : List Cell := [⟨head.pc,.dup⟩,⟨test.pc,.test .ifNil dst⟩]
  let (path,l,r) ← nilExit d a b dst after send.output cuts newCall
  let .nil :: rest := g.cases | none
  let paths := path :: rest.map fun t => Path.mk t cuts [] none none
  let links := [(l,r),((← oldCall.head?).pc,here.pc)]
  let (x,y) := ((← a.code[ix]?).pc,(← b.code[iy]?).pc)
  if swap then
    let reversed := paths.map Path.flip
    return (⟨y,x,.decision ⟨g,reversed⟩ here.pc head.pc⟩,links.map Prod.swap)
  return (⟨x,y,.decision ⟨g,paths⟩ head.pc here.pc⟩,links)

private def nilOffer (d : Policy) (a b : Body) (ix iy : Nat) : Option (Point × Relation) := do
  let x ← a.code[ix]?
  let g ← if let some q := loadAt a ix then do
      guard (loadAt b iy == some q)
      pure (Input.load q)
    else do
      guard (call x.label && ((a.code[ix+1]?).any (·.label == plain "dup") ||
        (b.code[iy+1]?).any (·.label == plain "dup")))
      let (key,post) ← (d.args.filterMap ReturnLaw.parse).find? fun (key,post) =>
        post == .nonFalse && ReturnLaw.matchesCall d.pool key x.label
      pure (Input.call x.label key post)
  guard (d.args.any (·.startsWith "nil-result:"))
  (optional d a b ix iy g false).orElse fun _ => optional d b a iy ix g true

-- Find a shared receiver. A difference may be a test of the value
-- itself or a sequence of checked predicates ending in a branch.
private def sharedReceiver (d : Policy) (a b : Body) (ix iy : Nat) : Option Nat := do
  let mut n := 1
  for _ in [ix+1:a.code.size] do
    let x ← a.code[ix+n]?
    if x.label == plain "dup" || !(b.code[iy+n]?).any (·.label == x.label) then break
    guard (Reads.pushArg d.pool x.label || (Reads.positional d.pool x.label).isSome)
    n := n+1
  let u := ix+n
  let test := if (a.code[u]?).any (·.label == plain "dup") then u+1
    else (Predicate.scan a.code (a.code.size-u) u).2
  guard ((a.code[test]?).any (tests ·.label) && Reads.startOf d.pool a u false == some ix)
  return n

-- The first point that has consumed the receiver is the candidate
-- reload. The branch may have taken either edge. Its test and target
-- are checked again for each concrete class of input.
private def consumedAt (d : Policy) (a : Body) (pc : Nat) (input : Token) : Option Trail :=
  (options d a pc input false).find? fun t => t.ending.stack.isEmpty

private def replayGate (d : Policy) (a : Body) (ix n : Nat) :
    Option (Input × Nat × List (Token × List Cell)) := do
  let first ← a.code[ix]?
  let test ← a.code[ix+n]?
  let live ← consumedAt d a test.pc (.bool true)
  let pc := live.ending.pc
  let k := a.code.findIdx (·.pc == pc)
  let base := Reads.input first.label (← a.code[k]?).label
  let calls := ((a.code.extract (ix+1) (ix+n)).map Op.label).toList
  let r : Reads.Receiver := ⟨base,calls⟩
  guard (Reads.matchesAt a k (r.base.next :: calls))
  let stop := (← a.code[k+n]?).pc
  let other ← consumedAt d a test.pc .other
  guard (other.ending.pc == pc)
  let yes := [(Token.bool true,live.cells.reverse),(Token.other,other.cells.reverse)]
  -- Prefer a proof covering false. The memoized-read contract only
  -- promises a replay on truthy inputs. Never apply it to false.
  if let some neg := consumedAt d a test.pc (.bool false) then
    if neg.ending.pc == pc then
      if let some laws := stableLaws d.args d.pool a r then
        return (.stable r laws,stop,(.bool false,neg.cells.reverse)::yes)
  let q : Reads.Change := ⟨base,calls,[],false,false,[],false,[]⟩
  return (.reread q (← repeatLaws d.args d.pool a q),stop,yes)

-- The surviving test need not have an aligned fallthrough on a
-- known nil. Link just the selected successor. The ordinary send
-- reaches the same test with unknown results and checks both edges.
private def exitOnNil (d : Policy) (a b : Body) (i j : Nat) (result : Token)
    (right : List Cell) : Option (Path × Nat × Nat) := do
  let ys := beyond d b j result
  let xs := beyond d a i .nil
  for l in xs do
    for r in ys do
      if let some q := syncAt l r then
        let x ← fetch a q.x
        let y ← fetch b q.y
        let taken := (← l.ending.stack.head?).takes q.kind
        let path : Path := ⟨.nil,l.cells.reverse,right ++ r.cells.reverse,some q,none⟩
        if taken then return (path,← x.dest,← y.dest)
        return (path,nextPC x,nextPC y)
  nilExit d a b i j result [] right

private def guarded (d : Policy) (a b : Body) (ix iy : Nat) (swap : Bool) :
    Option (Point × Relation) := do
  let n ← sharedReceiver d a b ix iy
  let (g,stop,values) ← replayGate d a ix n
  let v := iy+n
  let first ← a.code[ix+n]?
  let peer ← b.code[v]?
  let (branches,after,result,live,callPC) ←
    if Reads.matchesAt b v [plain "dup",plain "branchnil"] then do
      let guardOp ← b.code[v+1]?
      let follow ← guardOp.dest
      let cuts : List Cell := [⟨peer.pc,.dup⟩,⟨guardOp.pc,.test .ifNil follow⟩]
      pure (cuts,follow,Token.nil,cuts,nextPC guardOp)
    else do
      let (calls,send,next) ← sendAt d b v
      pure (calls,next,send.output,[],peer.pc)
  let (nilPath,l,r) ← exitOnNil d a b first.pc after result branches
  let positive := values.map fun (t,steps) =>
    Path.mk t steps live none (some (true,stop))
  let paths := nilPath :: positive
  let links := [(l,r),(stop,callPC)]
  let (x,y) := ((← a.code[ix]?).pc,(← b.code[iy]?).pc)
  if swap then
    return (⟨y,x,.decision ⟨g,paths.map Path.flip⟩ peer.pc first.pc⟩,links.map Prod.swap)
  return (⟨x,y,.decision ⟨g,paths⟩ first.pc peer.pc⟩,links)

private def readOffer (d : Policy) (a b : Body) (ix iy : Nat) : Option (Point × Relation) := do
  guard (d.args.contains "nil-comparison" || Reads.enabled d.args)
  (guarded d a b ix iy false).orElse fun _ => guarded d b a iy ix true

def offer (d : Policy) (a b : Body) : Suggest := fun x ix y iy => do
  if x.label == y.label then
    if let some nilCase := nilOffer d a b ix iy then return nilCase
    if let some read := readOffer d a b ix iy then return read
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
