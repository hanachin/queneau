import JumpEntry
import BranchEntry
import ScopedPolls
import FrameDetails
import FileNumberProof
import BodyCaptured
import BodyRequirements
import BodyFile
import BodyStandard
import BodyDispatch
import BodyReadRuntime
import BodyIdentityRuntime
import BodyGlobals
import BodyProjection
import BodySelected
import CallOmission
import Lean.Data.Json

/-! Read-only descriptions of successful comparisons. Both the command
    line and the standalone inventory take their locations and contracts
    from the same plans. No diagnostic can discharge an obligation. -/
namespace Site.Details
open Site
open Lean (Json toJson)

def label (p : Pool) (x : Body) : Option String := do
  let lit ← p[← x.frame.metadata[9]?]?
  String.fromUTF8? lit.bytes

private def subject (p : Pool) (x : Body) : Rule → Option String
  | .offset q => q.receiver.first.back?.bind (producer p x)
  | .exchange q => q.changes.head?.bind fun w => w.change.expression.back?.bind (producer p x)
  | .orderTest q => producer p x q.call
  | .number load _ => load[0]?.bind (producer p x)
  | .reversed l .. | .slice (.dynamic l) => producer p x l
  | .exception load _ => load[1]?.bind (pathName p x)
  | .leading _ v _ | .trailing v .. => v.back?.bind (producer p x)
  | _ => none

private def name : Rule → String
  | .interpolation .. => "literal-interpolation"
  | .offset .. => "array-index"
  | .exchange .. => "integer-order"
  | .exception .. => "exception-construction"
  | .number .. | .reversed .. | .orderTest .. => "numeric-predicates"
  | .leading .. | .trailing .. => "string-concatenation"
  | .aliasRead (.globalRead q) _ => if q.shorthand then "program-name-alias" else "global-alias"
  | .aliasRead .hashKey _ => "hash-key-alias"
  | .aliasRead (.method _) _ => "method-alias"
  | .slice .. => "endless-slice"

open Exec.Stack.Local in
private def details (a : Image) (i pc : Nat) (slot : Option Nat) : List (String × Json) :=
  let b := Exec.atIndex a i
  let allow := fun _ : Flow.Label => true
  let basic := fun (via : Option String) (arg : Option Nat) =>
    [("argument",toJson arg), ("via",toJson via)]
  match slot with
  | none => basic none none
  | some n =>
    match choice a i n pc allow with
    | some k => basic (some (if (parameter a i n).isSome then "formal" else "flow")) (some k)
    | none =>
      match strategy a i n pc allow with
      | none => basic (some "read") none
      | some exits =>
        let stops := (ending b n pc exits).map Op.pc
        let stores := (writes b n (reach b n pc exits)).filterMap fun op => do
          let (x,l) ← assignment b allow n op
          return Json.mkObj [("write_pc",toJson op.pc),("producer_pc",toJson x),
            ("instruction",.str l.opcode),("subject",toJson (producer a.pool b l))]
        let via := if guarded a i n pc allow then "guarded" else "assigned"
        basic (some via) none ++ [("stores",.arr stores.toArray),("must_raise",toJson stops)]

-- With no sends routed into other ISeqs, identify the original input
-- required by this comparison. The theorem is conditional on its type.
private def origin (a : Image) (i : Nat) (t : Exec.Point) : Json :=
  let info := details a i
  match Exec.Stack.Source.infer (Exec.atIndex a i) (fun _ => true) t.x t.part with
  | .number pc l _ =>
    let (kind,n) := match l with
      | ⟨"getlocal_WC_0",_,[.word (k+3)]⟩ => ("local",some k)
      | ⟨"getlocal_WC_1",_,[.word (k+3)]⟩ => ("captured",some k)
      | ⟨"getinstancevariable",_,_⟩ => ("instance",none)
      | ⟨"send",_,_⟩ => ("result",none)
      | _ => ("literal",none)
    Json.mkObj <| [("kind",.str kind), ("pc",toJson pc), ("slot",toJson n),
      ("reversed",.bool false)] ++ info pc (if kind == "local" then n else none)
  | .reversed k _ => Json.mkObj <| [("kind",.str "local"), ("pc",toJson t.x), ("slot",toJson k),
      ("reversed",.bool true)] ++ info t.x (some k)
  | .site | .none => .null

private def factory (args : List String) (a : Image) (i : Nat) (t : Exec.Point) : Json := Id.run do
  let .law _ (.exception load n) _ _ := t.part | return .null
  let some src := Exec.Stack.Exceptions.identify args a.pool (Exec.atIndex a i) (fun _ => true)
      t.x load n | return .null
  return Json.mkObj [("class",.str src.name),("builtin",.bool (builtin src.name)),
    ("lookup_pc",toJson src.pc),("argc",toJson src.argc)]

-- Report which supplied declarations are needed by this specific site,
-- without attributing unrelated file-wide assumptions to it.
def returnClause : Predicate.Source → Option String
  | .returned _ name post =>
    let word := match post with
      | .nonNil => "non-nil"
      | .nonFalse => "non-false"
      | .truthy => "truthy"
    some (word ++ ":" ++ name)
  | _ => none

-- Several paths may justify the same name change. Removing each
-- declaration in isolation can then report an empty set. Retain one
-- sufficient subset, preferring earlier declarations.
def witness (args : List String) (valid : List String → Bool) :=
  args.foldr (fun arg keep =>
    let less := keep.erase arg
    if valid less then less else keep) args

def skipClause (c : Fallthrough.Change) : Option String :=
  if c.conversion then some "string-conversion" else returnClause (.returned c.call c.name c.given)

def decisionTerms (d : Exec.Decision.Cut) :=
  if d.gate.canReplay then (Exec.Elision.name :: d.required).eraseDups else d.required

-- The producer is the last instruction before the comparison on the
-- left, and before the predicate on the right, including in the local case.
open Exec.Stack.Origin in
private def exchangeInfo (q : OrderTest) (u v : Nat) : List (String × Json) :=
  let left := previous (previous u q.exchange.test.call) q.call
  let right := previous (previous v (send q.test.pred 0)) q.call
  [("order_test",Json.mkObj [("producer_pc",toJson [left,right]),("literal",toJson 0),
    ("comparison",.str q.exchange.test.name),("intermediate",.str q.test.op),
    ("predicate",.str q.test.pred)])]

private def orderTest (args : List String) (p : Pool) (x : Body) (part : Exec.Part) :=
  match part with
  | .law _ (.orderTest q) u v => exchangeInfo q u v
  | .law _ (.reversed l event t) u v =>
    if numeric args p x l || !OrderedRead.valid args p x l event t then []
    else exchangeInfo (OrderedRead.pair l event t) u v
  | _ => []

def obligation (args : List String) (a : Image) (i : Nat) (x y : Body) (t : Exec.Point) :
    Option Json := do
  let p := a.pool
  let (u,v,mode,source,declared) ← match t.part with
    | .same | .endPC | .terminal _ => none
    | .law _ rule u v =>
      let contracts := match rule with
        | .interpolation .. => ["literal-interpolation"]
        | .offset q => ((q.required p x).getD []).eraseDups
        | .orderTest q => witness args (fun terms => q.valid terms p x)
        | .reversed l .. =>
          -- FileNumber.declared supplies the scoped alternative below.
          let kind := if ordinaryNumber args p x l then "number:" else "integer-order:"
          name rule :: ((producer p x l).map (kind ++ ·)).toList
        | .exchange q => (q.changes.filterMap fun w => w.change.declaration (producer p x)).eraseDups
        | .aliasRead (.globalRead q) _ => witness args (q.valid · p)
        | .aliasRead (.method q) _ => witness args (q.valid · p)
        | _ => name rule :: args.filter fun arg => arg != name rule && !authorized (args.erase arg) p x rule
      let required := (FileNumber.declared args p x rule).getD contracts
      pure (u,v,rule.mode,subject p x rule,required)
    | .identity c u v =>
      pure (u,v,Identity.mode,some c.info.type,c.requires)
    | .skip c u v =>
      pure (u,v,c.used,some c.name,(skipClause c).toList)
    | .pick q _ _ _ u v => do
      let needed ← q.required args p x
      let subject := match q with
        | .read r => (r.names p x).bind List.getLast?
        | .literal src _ => some src.condition
      pure (u,v,q.mode,subject,needed.eraseDups)
    | .hoist c => do
      let needed ← c.read.key.required p x
      pure (c.tree.x,c.tree.y,0,some "stable-read",Exec.Elision.name :: needed)
    | .decision d i j =>
      pure (i,j,d.mode,some "conditional-paths",decisionTerms d)
    | .read c _ _ u v => do
      let declaration ← c.contract p x
      let needed := if c.pureOK args p x then declaration.required c.post args
        else Reads.memoRequired declaration.result c.post args
      let operators := (c.filters.map Predicate.Unary.assumption).eraseDups
      let prior ← c.gates.mapM fun g => do
        let before := g.read c.base
        let d ← before.contract p x
        return d.required before.post args
      pure (u,v,Reads.mode,some declaration.result,(prior.flatten ++ needed ++ operators).eraseDups)
    | .observed c u v =>
      let post := if c.consumer.mark == .conditional then 2 else 0
      let names := ((c.left ++ c.right).map Predicate.Unary.assumption).eraseDups
      let subject := match c.source with
        | .returned _ name _ => some name
        | _ => none
      pure (u+post,v+post,c.used,subject,names ++ (returnClause c.source).toList)
    | .guard kind g h u v => do
      let q ← Guard.proveGraphs args p g h
      let source := q.need.bind fun c => producer p x c.label
      let required := witness args fun keep =>
        (Guard.proveGraphs keep p g h).any (fun proof => proof.kind == kind)
      pure (u,v,kind,source,required)
  return Json.mkObj <| orderTest args p x t.part ++ [("before",toJson [t.x,u]), ("after",toJson [t.y,v]),
    ("numeric_source",origin a i t), ("exception_source",factory args a i t),
    ("uniform",.bool (!Exec.Elision.fork t.part && Exec.Stack.Uniform.supports args a.pool t.part)),
    ("rule",toJson mode), ("subject",toJson source), ("requires",toJson declared),
    ("active",toJson ((Exec.active x u).map Exec.Handler.kind)),
    ("resume",toJson (((Exec.active x u).zip (Exec.active y v)).map fun (l,r) => [l.cont,r.cont]))]

def omittedPoll (b : Body) (left : Bool) (plan : Exec.Plan) (pc : Nat) : Option (Nat × Json) := do
  let op ← Exec.fetch b pc
  let (rule,law,dst,origins) ← if Exec.Elision.isTest b pc then do
    let starts := plan.filter (fun t => Exec.Elision.marker b left t == some pc ||
      (Exec.Elision.pathPolls left t).contains pc)
    guard (!starts.isEmpty)
    pure (Exec.Elision.mode,Exec.Elision.name,← op.dest,starts.map (·.x))
  else do
    let starts := plan.filter fun t =>
      (Exec.Elision.pathPolls left t).contains pc ||
        (match t.part with
        | .same => (if left then t.x else t.y) == pc
        | _ => false)
    guard (!starts.isEmpty)
    pure (Exec.Jumps.mode,Exec.Jumps.name,← Exec.Jumps.forward b pc op,starts.map (·.x))
  let side := if left then "before" else "after"
  return (rule,Json.mkObj [("origins",toJson origins),(side,toJson [pc,Exec.nextPC op]),
    ("target",toJson dst),("rule",toJson rule),("opcode",toJson op.label.opcode),
    ("requires",toJson [law]),("side",.str side),
    ("effect",.str "no interrupt, unchanged state"),("omitted",.str "poll")])

structure Selection where
  branch : Bool
  jump : Bool
  maps : Exec.Maps
  owedBefore : Option Exec.Jumps.Masks
  owedAfter : Option Exec.Jumps.Masks
  supplement : Bool
  moves : Option (Nat → List Exec.Frames.Span)

def selection (m : Nat) (args : List String) (a b : Image) : Option Selection := do
  if m == Exec.Stack.Composed.mode then
    if Exec.Stack.Composed.accept args a b then
      return ⟨false,false,Exec.Stack.Composed.maps args a b,none,none,true,none⟩
    let extra := !Exec.Frames.Mixed.accept args a b
    guard (!extra || Exec.Frames.Mixed.Numbers.accept args a b)
    let terms := if extra then Exec.Stack.NumberAdmission.search args a b else args
    return ⟨false,false,Exec.Frames.Mixed.maps terms a b,none,none,extra,
      some (Exec.Frames.Mixed.spans terms a b)⟩
  let direct := m != Exec.Jumps.mode && Exec.check m args a b
  let plain := direct && Exec.Stack.Compatibility.approved args a (Exec.plans m args a b)
  let forward := !direct && Exec.Jumps.accept m args a b &&
    Exec.Stack.Compatibility.approved args a (Exec.Jumps.maps m args a b)
  let branch := !plain && !forward && Exec.Elision.accept m args a b
  unless plain || forward || branch do
    if Exec.Stack.NumberAdmission.accept m args a b then
      let hints := Exec.Stack.NumberAdmission.search args a b
      return ⟨false,false,Exec.plans m hints a b,none,none,true,none⟩
    guard (m == 4096 && Exec.Stack.ScopedPolls.accept args a b)
    return ⟨true,true,Exec.Stack.ScopedPolls.plans args a b,
      some (Exec.Elision.leftDue m args a b),some (Exec.Elision.rightDue m args a b),true,none⟩
  let jump := forward || branch
  let prior := if branch then some (Exec.Elision.leftMask m args a b) else none
  let extra := if branch then some (Exec.Elision.rightMask m args a b)
    else if forward then some (Exec.Jumps.mask m args a b) else none
  let maps := if branch then Exec.Elision.maps m args a b
    else if forward then Exec.Jumps.maps m args a b else Exec.plans m args a b
  let owedBefore := if branch then some (Exec.Elision.leftDue m args a b) else prior
  let owedAfter := if branch then some (Exec.Elision.rightDue m args a b) else extra
  return ⟨branch,jump,maps,owedBefore,owedAfter,false,none⟩

private def blockNumber (row : Json) (t : Exec.Point) (n : Nat)
    (w : Exec.Stack.NumberScope.Address) : Json :=
  let k := w.key
  let scope := Json.mkObj [("path",toJson k.path),("method",toJson k.method),
    ("parent",toJson w.parent),("receiver",toJson k.receiver),("receiver_slot",toJson w.receiverSlot),
    ("selector",toJson k.selector),("call_pc",toJson [w.before,w.after]),
    ("argument",toJson k.position),("name",toJson k.name),("slot",toJson n),
    ("read_pc",toJson [t.x-2,t.y-2]),("assumes",toJson ["numeric-on-every-entry","private-slot"])]
  let row := row.setObjVal! "requires" (toJson ["numeric-predicates",k.term])
  row.setObjVal! "block_number" scope

open Exec.Stack in
private def assignedNumber (a : Image) (i : Nat) (t : Exec.Point) (n : Nat)
    (left right : List NumberStores.Write) : Json :=
  let direct := NumberStores.adjacent a i n (t.x-2) left
  let sends := left.any fun w => w.source.opcode == "send"
  let assumes := (if sends then ["numeric-result"] else []) ++ (if direct then [] else ["private-slot"])
  let sources := (left.zip right).map fun (x,y) => Json.mkObj [
    ("instruction",.str x.source.opcode),("subject",toJson (producer a.pool (Exec.atIndex a i) x.source)),
    ("producer_pc",toJson [x.fromPC,y.fromPC]),("write_pc",toJson [x.pc,y.pc])]
  Json.mkObj [("slot",toJson n),("read_pc",toJson [t.x-2,t.y-2]),
    ("immediate",toJson direct),("stores",toJson sources),("assumes",toJson assumes)]

open Exec.Stack in
def selectedObligation (args : List String) (a b : Image) (i : Nat) (x y : Body)
    (supplement : Bool) (t : Exec.Point) (branch : Bool := false) : Option Json := do
  let row ← obligation args a i x y t
  if supplement && branch && Exec.Elision.fork t.part then
    -- Report the two whole-body masks and their subsets of quiet sites
    -- using only the original declarations, just as in ScopedPolls.binary.
    let bounds := Json.mkObj [
      ("before",toJson (Exec.Elision.leftMask 4096 args a b i)),
      ("after",toJson (Exec.Elision.rightMask 4096 args a b i)),
      ("quiet_before",toJson (Exec.Elision.leftDue 4096 args a b i)),
      ("quiet_after",toJson (Exec.Elision.rightDue 4096 args a b i))]
    return row.setObjVal! "branch_polls" bounds
  if !supplement || NumberAdmission.ordinary args a i t then return row
  let q ← NumberEvidence.identify args a b i t
  match q.via with
  | .formal w => return blockNumber row t q.input.slot w
  | .stored left right =>
    let row := row.setObjVal! "requires" (toJson ["numeric-predicates"])
    return row.setObjVal! "assigned_number" (assignedNumber a i t q.input.slot left right)

-- A retained to_s needs only a result contract. A removed conversion
-- or cached second call also owes the effects in Omission.complete.
def duty : Exec.Omission.Duty → String
  | .completes => "completes"
  | .reference => "reference"
  | .state => "state"
  | .polls => "polls"

private def erased (args : List String) (a : Image) (x : Body) (t : Exec.Point) : Bool :=
  match t.part with
  | .read c .. =>
    !c.pureOK args a.pool x && c.memoOK args a.pool
  | .guard _ g h .. =>
    (Guard.proveGraphs args a.pool g h).any (fun q => q.need.isNone)
  | .identity .. => true
  | _ => false

-- Structural rows owe no runtime declaration. Show the original
-- instructions and both saved PCs used to route a return interrupt.
def spanSite (a : Image) (i : Nat) (x y : Body) (span : Exec.Frames.Span) : Option Json := do
  let t := span.point
  let row ← Exec.Frames.detail a i x y span
  let row := row.setObjVal! "before" (toJson [t.x,span.u])
  let row := row.setObjVal! "after" (toJson [t.y,span.v])
  let row := row.setObjVal! "rule" (toJson 8)
  let row := row.setObjVal! "requires" (.arr #[])
  if Exec.Frames.Mixed.shifted span then return row
  let row := row.setObjVal! "saved" (toJson [t.x+1,t.y+1])
  let row := row.setObjVal! "active" (toJson ((Exec.active x (t.x+1)).map Exec.Handler.kind))
  return row.setObjVal! "resume" (toJson (((Exec.active x (t.x+1)).zip (Exec.active y (t.y+1))).map
    fun (l,r) => [l.cont,r.cont]))

def tailSite (a : Image) (i : Nat) (x y : Body) (plan : Exec.Plan) (t : Exec.Point) : Option Json := do
  let .terminal e := t.part | none
  spanSite a i x y (Exec.Stack.Composed.span plan t.x t.y e)

def moveSites (a : Image) (i : Nat) (x y : Body) (sel : Selection) : Option (Array Json) := do
  let some spans := sel.moves | return #[]
  let mut rows := #[]
  for t in spans i do
    match t.change with
    | .same | .endPC => continue
    | _ => rows := rows.push (← spanSite a i x y t)
  return rows

private def sites (m : Nat) (args : List String) (a b : Image) (picked : Selection) : Option (Array Json) := do
  let mut rows := #[]
  for ((x,y),i) in (a.bodies.zip b.bodies).toList.zipIdx do
    if x = y then continue
    let plan := picked.maps i
    rows := rows ++ (← moveSites a i x y picked)
    let add := fun (row : Json) => row.setObjVal! "record" (toJson i)
    for t in plan do
      match t.part with
      | .same | .endPC => continue
      | .terminal _ =>
        if m == Exec.Stack.Composed.mode then rows := rows.push (← tailSite a i x y plan t)
      | _ =>
        let row ← selectedObligation args a b i x y picked.supplement t picked.branch
        let row := if erased args a x t then
            row.setObjVal! "omission" (toJson (Exec.Omission.duties.map duty))
          else row
        rows := rows.push (add row)
    let before ← ((picked.owedBefore.map (· i)).getD []).mapM (omittedPoll x true plan)
    let after ← ((picked.owedAfter.map (· i)).getD []).mapM (omittedPoll y false plan)
    for (_,row) in before ++ after do
      rows := rows.push (add row)
    if x.frame.states != y.frame.states then
      guard (picked.jump && Exec.Reassignment.row args a b i)
      rows := rows.push (add <| Json.mkObj [("requires",toJson [Exec.Reassignment.name]),
        ("slots",toJson (Exec.Reassignment.changes x y)), ("subject",.str "captures")])
    guard (rows.size ≤ 4096)
  guard (!rows.isEmpty)
  return rows

def dispatch (m : Nat) (args : List String) (prior : Option Exec.Batch.Saved) (left right : IBF.Input) :=
  if m == Exec.Stack.Composed.mode then Exec.Frames.Mixed.dispatch args prior left right
  else Exec.Stack.ScopedPolls.dispatch m args prior left right

def inspect (m : Nat) (args : List String) (left right : IBF.Input) : Option (Nat × Array Json) := do
  let (.ok (some n),saved) := dispatch m args none left right | none
  let (.ok (some (a,b)),_) := Exec.Batch.inputs args saved left right | none
  let picked ← selection m args a b
  return (n, ← sites m args a b picked)

-- A reported set of obligations always has a successful comparison of
-- *both full images* under those declarations, including the frame and
-- handler checks. This says nothing about whether a declaration is true.
theorem checked {m : Nat} {args : List String} {left right : IBF.Input} {n : Nat} {rows : Array Json}
    (ok : inspect m args left right = some (n,rows)) :
    (dispatch m args none left right).1 = .ok (some n) := by
  unfold inspect at ok
  split at ok <;> try contradiction
  rename_i k saved eq
  split at ok <;> try contradiction
  simp only [bind,Option.bind,pure] at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  dsimp only at ok
  cases ok
  rw [eq]

theorem composed_checked {args : List String} {left right : IBF.Input} {n : Nat} {rows : Array Json}
    (ok : inspect Exec.Stack.Composed.mode args left right = some (n,rows)) :
    Exec.Stack.Composed.verify args left right = .ok (some n) ∨
    Exec.Frames.Mixed.verify args left right = .ok (some n) ∨
    Exec.Frames.Mixed.Numbers.verify args left right = .ok (some n) := by
  apply Exec.Frames.Mixed.dispatch_checked (prior := none)
  simpa only [dispatch,beq_self_eq_true,if_true] using checked ok

def unavailable := Json.mkObj [("status",.str "unavailable")]

def report (m : Nat) (args : List String) (left right : IBF.Input) : Json := Id.run do
  let some (n,rows) := inspect m args left right | return unavailable
  let result := Json.mkObj [("status",.str "checked"),("changed",toJson n),("sites",.arr rows)]
  return if result.compress.utf8ByteSize < 1048500 then result else unavailable

-- Look only for a repeated zero-argument call on self. A partial shape
-- match is not an explanation. Pass the hypothetical contracts through
-- the same full-image checker and never through the verdict channel.
private def candidate (left right : IBF.Input) : Option (List String) := do
  let .ok (some (a,b)) := readPair [] left right | none
  let mut names := []
  for (x,y) in a.bodies.zip b.bodies do
    if x = y then continue
    for (op,j) in x.code.toList.zipIdx do
      if op.label.opcode != "branchunless" then continue
      let some e := Reads.search [] a.pool x j | continue
      let some name := e.change.memoName a.pool | continue
      names := name :: names
  let [name] := names.eraseDups | none
  return ["non-false:" ++ name, "unobserved-repeat:" ++ name]

def hypothetical (left right : IBF.Input) : Json :=
  match candidate left right with
  | none => unavailable
  | some args =>
    let result := report Reads.mode args left right
    if result.getObjValD "status" == .str "checked" then
      result.setObjVal! "status" (.str "hypothetical")
    else unavailable

end Site.Details
