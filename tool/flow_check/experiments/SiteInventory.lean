import JumpEntry
import BranchEntry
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
import experiments.CompositionIBF
import experiments.Observation
import Lean.Data.Json

/-! Development audit of the production comparison. Count static law
    applications, not runtime executions. Every visit needs its own
    evidence. The JSON describes obligations, not discharged assumptions. -/
open Site
open Lean (Json toJson)

private def label (p : Pool) (x : Body) : Option String := do
  let lit ← p[← x.frame.metadata[9]?]?
  String.fromUTF8? lit.bytes

private def subject (p : Pool) (x : Body) : Rule → Option String
  | .offset q => q.receiver.first.back?.bind (producer p x)
  | .exchange q => q.changes.head?.bind fun w => w.change.expression.back?.bind (producer p x)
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
  | .number .. | .reversed .. => "numeric-predicates"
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
private def returnClause : Predicate.Source → Option String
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
private def witness (args : List String) (valid : List String → Bool) :=
  args.foldr (fun arg keep =>
    let less := keep.erase arg
    if valid less then less else keep) args

private def skipClause (c : Fallthrough.Change) : Option String :=
  if c.conversion then some "string-conversion" else returnClause (.returned c.call c.name c.given)

private def decisionTerms (d : Exec.Decision.Cut) :=
  if d.gate.canReplay then (Exec.Elision.name :: d.required).eraseDups else d.required

private def obligation (args : List String) (a : Image) (i : Nat) (x y : Body) (t : Exec.Point) :
    Option Json := do
  let p := a.pool
  let (u,v,mode,source,declared) ← match t.part with
    | .same | .endPC | .terminal _ => none
    | .law _ rule u v =>
      let contracts := match rule with
        | .interpolation .. => ["literal-interpolation"]
        | .offset q => ((q.required p x).getD []).eraseDups
        | .exchange q => (q.changes.filterMap fun w => w.change.declaration (producer p x)).eraseDups
        | .aliasRead (.globalRead q) _ => witness args (q.valid · p)
        | .aliasRead (.method q) _ => witness args (q.valid · p)
        | _ => name rule :: args.filter fun arg => !authorized (args.erase arg) p x rule
      pure (u,v,rule.mode,subject p x rule,contracts)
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
  return Json.mkObj [("before",toJson [t.x,u]), ("after",toJson [t.y,v]),
    ("numeric_source",origin a i t), ("exception_source",factory args a i t),
    ("uniform",.bool (!Exec.Elision.fork t.part && Exec.Stack.Uniform.supports args a.pool t.part)),
    ("rule",toJson mode), ("subject",toJson source), ("requires",toJson declared),
    ("active",toJson ((Exec.active x u).map Exec.Handler.kind)),
    ("resume",toJson (((Exec.active x u).zip (Exec.active y v)).map fun (l,r) => [l.cont,r.cont]))]

-- A whole-entry certificate needs only a typed slot list and common
-- integer and frame behavior. Never extrapolate it to a sibling ISeq.
open Exec.Stack.Formals in
private def integerEntry (m : Nat) (args : List String) (a b : Image) (i : Nat) : Json := Id.run do
  let maps := Exec.plans m args a b
  let ns := slots a maps i
  if !check a maps i ns then
    if (Exec.Stack.Origin.rows (Exec.atIndex a i)).all (·.child == 0) then return .null
    let allow : Exec.Stack.Captured.Allow := fun _ _ => true
    let w := Exec.Stack.Captured.propose a maps allow [i]
    if !Exec.Stack.Captured.entryOnly a w i || !Exec.Stack.Captured.check a maps allow w then
      return .null
    let form := Exec.signature (Exec.atIndex a i)
    return Json.mkObj [("theorem",.str "Site.Exec.Stack.Captured.binary"),
      ("slots",toJson (w.view i).here),("scope",toJson w.scope),
      ("arguments",toJson ((w.view i).here.map (Exec.Stack.Local.ordinal form)))]
  let body := Exec.atIndex a i
  return Json.mkObj [("theorem",.str "Site.Exec.Stack.Formals.binary"),
    ("slots",toJson ns),("arguments",toJson (ns.map (Exec.Stack.Local.ordinal (Exec.signature body))))]

namespace ContractsReport
open Exec.Stack

private def steps : Unpack.Route → Nat → List Json
  | .read ..,_ => []
  | .splat id e inner,pc =>
    let x := Origin.previous pc (word "splatarray" id e)
    Json.mkObj [("operation",.str "splatarray"),("pc",toJson x)] :: steps inner x
  | .rest _ r inner,_ =>
    let name := if r.form.flags == 1 then "drop-leading" else "drop-trailing"
    Json.mkObj [("operation",.str name),("pc",toJson r.first),
      ("width",toJson r.form.width)] :: steps inner r.first

private def readArray (a : Image) (i pc : Nat) : Option Json := do
  let b := Exec.atIndex a i
  let r ← Unpack.trace b pc
  let subject := producer a.pool b (word "getlocal_WC_0" (r.slot+3))
  return Json.mkObj [("pc",toJson (r.readPC pc)), ("slot",toJson r.slot),
    ("name",toJson subject),("steps",toJson (steps r pc).reverse),
    ("theorem",.str "Site.Exec.Stack.Unpack.Model.provides")]

private def literalValue : Flow.Machine.Value → Json
  | .nil => Json.null
  | .bool b => toJson b
  | .integer x => toJson x
  | .ref id => Json.mkObj [("pool",toJson id)]

private def provider (a : Image) (i : Nat) : Binding.Provider → Json
  | .constant v => Json.mkObj [("literal",literalValue v)]
  | .packed q r =>
    Json.mkObj [("operation",.str "expandarray"),("pc",toJson r.first),
      ("width",toJson r.form.width),("flags",toJson r.form.flags),
      ("load",.str q.opcode),("template",toJson q.index),("stack_index",toJson r.index),
      ("literal",literalValue (q.value r)),("theorem",.str "Site.Exec.Stack.Unpack.packed_value")]
  | .argument n k => Json.mkObj [("slot",toJson n),("argument",toJson k)]
  | .field root r =>
    let post := r.form.flags ≥ 2
    let kind := if r.form.restAt == some r.index then "rest"
      else if post then "trailing" else "leading"
    let col := if kind == "rest" then none else some (r.index - r.form.start)
    Json.mkObj [("operation",.str "expandarray"),("root",toJson root),("pc",toJson r.first),
      ("width",toJson r.form.width),("flags",toJson r.form.flags),("kind",.str kind),
      ("load",toJson (readArray a i r.first)),("column",toJson col),("stack_index",toJson r.index)]
  | .operation l => Json.mkObj [("operation",.str l.opcode),
    ("subject",toJson (producer a.pool (Exec.atIndex a i) l))]

private def onPath (g : Lineage.Cases) : Json :=
  toJson ([(g.absent,"nil"),(g.negative,"false"),(g.positive,"truthy")].filterMap fun (ok,name) =>
    if ok then some name else none)

private def traceFields (a : Image) (i : Nat) (rs : List Lineage.Request) (fixed := false) : List (String × Json) :=
  let through := rs.filterMap fun r => match r with
    | .input pc slot g => some <| Json.mkObj [("slot",toJson slot), ("pc",toJson pc),
      ("argument",toJson (Local.position (Exec.signature (Exec.atIndex a i)) slot)),
      ("when",onPath g)]
    | _ => none
  let sources := rs.filterMap fun r => match r with
    | .output pc g src => some <| Json.mkObj [("pc",toJson pc), ("source",provider a i src),
      ("when",onPath g)]
    | _ => none
  let polls := rs.filterMap fun r => match r with
    | .poll pc d => some (pc,d)
    | _ => none
  let throughOps := rs.filterMap fun r => match r with
    | .operands pc => some pc
    | _ => none
  let retained := rs.filterMap fun r => match r with
    | .protect slot g => some (slot,g)
    | _ => none
  [("inputs",toJson through), ("assignments",toJson sources),
    ("operand_effects",toJson throughOps.eraseDups),
    ("preserved_stack_at_polls",toJson polls.eraseDups)] ++
    (if fixed then [("private_slots",toJson (retained.map Prod.fst).eraseDups)]
     else [("preserved_properties",toJson (retained.eraseDups.map fun (slot,g) =>
       Json.mkObj [("slot",toJson slot),("when",onPath g)]))])

private def traced (a : Image) (i n : Nat) (rs : List Lineage.Request) : Json :=
  Json.mkObj ([("slot",toJson n),("theorem",.str "Site.Exec.Stack.Lineage.resolved")] ++ traceFields a i rs)

private def originAt (a : Image) (i : Nat) (e : Delivery.Evidence) : Json :=
  let subject := match e.target.test with
    | .lookup name =>
      let paths := e.requests.filterMap fun r => match r with
        | .output _ _ (.operation l) => pathName a.pool (Exec.atIndex a i) l
        | _ => none
      [("owner",toJson name), ("paths",toJson paths.eraseDups)]
    | .exact v => [("value",provider a i (.constant v))]
  Json.mkObj ([("depth",toJson e.target.depth),("theorem",.str "Site.Exec.Stack.Delivery.dispatch")] ++
    subject ++ traceFields a i e.requests true)

private def value (a : Image) (i : Nat) : Context.Input → Json
  | .operation op => provider a i (.operation op)
  | .slot n (.flow rs) => traced a i n rs
  | .slot n (.argument k) => provider a i (.argument n k)
  | .slot n (.joined k entries filtered sources) =>
    let fromValues := sources.map fun (pc,src) =>
      Json.mkObj [("pc",toJson pc),("source",provider a i src)]
    Json.mkObj [("slot",toJson n),("argument",toJson k),
      ("entry_pcs",toJson entries.eraseDups),("when_truthy",toJson filtered),
      ("include_entry",toJson !entries.isEmpty),("assignments",toJson fromValues)]
  | .slot n (.stored filtered sources stops) =>
    let fromValues := sources.map fun (pc,src) =>
      Json.mkObj [("pc",toJson pc),("source",provider a i src)]
    Json.mkObj [("slot",toJson n),("when_truthy",toJson filtered),
      ("assignments",toJson fromValues),("must_raise",toJson (stops.map Op.pc))]

private def variableInput (a : Image) (i n : Nat) : Binding.Variable → Json
  | .direct r => value a i (.slot n r)
  | .mixed r =>
    let sources := r.sources.map fun (pc,src) =>
      Json.mkObj [("pc",toJson pc),("source",provider a i src)]
    Json.mkObj [("slot",toJson n),("argument",toJson r.argument),
      ("include_entry",.bool true),("when_truthy",.bool r.refined),("assignments",toJson sources)]

private abbrev ValueDemand :=
  Exceptions.Location ⊕ Context.TextInput ⊕ Context.NumberInput ⊕ Option Contracts.Need

private def fromValue (a : Image) (i : Nat) :
    ValueDemand → List (String × Json)
  | .inl loc => [("contract",.str "exception-construction"),("class",.str loc.name),
    ("lookup_pc",toJson loc.pc),("argc",toJson loc.argc)]
  | .inr (.inl s) => [("contract",.str "string-concatenation"),("input",value a i s.value),
    ("temporary",.bool s.tail.isSome),("copied",.bool s.copy.isSome),
    ("protected",toJson ((s.copy.map (·.2)).getD #[] |>.map (·.opcode)))]
  | .inr (.inr (.inl n)) =>
    [("contract",.str "numeric-predicates"),("input",value a i n.value),
      ("reversed",.bool n.reversed),("comparison",.str n.test.op)]
  | .inr (.inr (.inr none)) => [("contract",.str "string-conversion")]
  | .inr (.inr (.inr (some c))) =>
    let result := match c.result with
      | .nonNil => "non-nil"
      | .nonFalse => "non-false"
      | .truthy => "truthy"
    [("contract",.str "returns"),("result",.str result),("input",provider a i (.operation c.label))]

private def operand (a : Image) (i : Nat) : Prepared.Source → Json
  | .slot n r => variableInput a i n r
  | .operation op => provider a i (.operation op)
  | .accepted n calls =>
    let witnesses := calls.map fun r =>
      Json.mkObj [("pc",toJson r.pc),("depth",toJson r.depth),
        ("subject",toJson (producer a.pool (Exec.atIndex a i) r.call))]
    Json.mkObj [("slot",toJson n),("on_return_from",toJson witnesses)]

private def aliasOrValue (a : Image) (i : Nat) : Aliases.Demand ⊕ ValueDemand → List (String × Json)
  | .inl (.globals q) => [("contract",.str (if q.shorthand then "program-name-alias" else "global-alias")),
    ("names",toJson [sym a.pool q.first,sym a.pool q.second])]
  | .inl (.method q) => [("contract",.str "method-alias"),("class",.str q.kind.name),
    ("names",toJson [sym a.pool q.first,sym a.pool q.second]),("argc",toJson q.argc),("guarded",.bool q.guarded)]
  | .inl (.keys q) => [("contract",.str "hash-key-alias"),
    ("receiver_pc",toJson q.pc),("input",operand a i q.source),
    ("argument_setup",toJson (q.earlier.reverse.map (·.opcode)))]
  | .inr other => fromValue a i other

private abbrev Other := Predicate.Change ⊕ Ranges.Demand ⊕ Aliases.Demand ⊕ ValueDemand

private def previous (a : Image) (i : Nat) : Other → List (String × Json)
  | .inl c =>
    let result := match c.consumer with
      | .value => "value"
      | .discard => "discard"
      | .test .. => "branch"
    [("contract",.str "predicates"),("use",.str result),
     ("postcondition",toJson (returnClause c.source)),
     ("producer",.str (match c.source with
        | .any => "any"
        | .returned .. => "call"
        | .literal .. => "literal")),
     ("left",toJson (c.left.map Predicate.Unary.name)),("right",toJson (c.right.map Predicate.Unary.name))]
  | .inr (.inl (.dynamic r start)) => [("contract",.str "endless-slice"),("receiver_pc",toJson r.pc),
    ("receiver",operand a i r.source),("start",operand a i start),
    ("argument_setup",toJson (r.earlier.reverse.map (·.opcode)))]
  | .inr (.inl (.literal r x)) => [("contract",.str "endless-slice"),("receiver_pc",toJson r.pc),
    ("receiver",operand a i r.source),("start",Json.mkObj [("frozen_range_start",toJson x)])]
  | .inr (.inr other) => aliasOrValue a i other

private abbrev PreviousDemand := Fallthrough.Change ⊕ Context.ReadInput ⊕ Other

private def repeatedClaim (args : List String) (a : Image) (i : Nat) (q : Reads.Change) (source : Json) :
    List (String × Json) :=
    let c := q.contract a.pool (Exec.atIndex a i)
    let stable := q.pureOK args a.pool (Exec.atIndex a i)
    [("contract",.str "repeated-read"),("input",source),
     ("non_false",if q.allowFalse then .null else toJson (c.map Reads.Contract.result)),
     ("requires_truthy",toJson (q.strong && !q.allowFalse)),
     ("postcondition",toJson (c.map fun d => Reads.postName q.post d.result args)),
     ("filters",toJson (q.filters.map Predicate.Unary.name)),
     ("checkpoints",Json.arr (q.gates.map fun g =>
       let read := g.read q.base
       let d := read.contract a.pool (Exec.atIndex a i)
       Json.mkObj [("postcondition",toJson (d.map fun r => Reads.postName read.post r.result args)),
         ("branch",toJson (g.jump false).name), ("reload",toJson g.reload)]).toArray),
     ("unobserved_repeat",if stable then .null else toJson (q.memoName a.pool)),
     ("pure",toJson (if stable then (c.map Reads.Contract.pureReads).getD [] else []))]

private def conditionalClaim (d : Exec.Decision.Cut) (source : Json) : List (String × Json) :=
    [("contract",.str "conditional-paths"),("requires",toJson (decisionTerms d)),("input",source),
     ("cases",toJson (d.paths.map fun path => Json.mkObj [
       ("input",.str (match path.input with
         | .nil => "nil" | .bool b => toString b | .other => "other truthy value"
         | .symbol _ => "symbol")),
       ("replay",match path.again with
         | none => .null
         | some (left,k) => Json.mkObj [("side",.str (if left then "before" else "after")),
             ("end",toJson k),("theorem",.str "Site.Exec.Decision.restore_side")]),
       ("joint",match path.joint with
         | none => .null
         | some z => Json.mkObj [("before",toJson z.x),("after",toJson z.y),
             ("test",toJson z.kind.name),("theorem",.str "Site.Exec.Decision.Joint.take")]),
       ("before",toJson (path.left.map (·.pc))),("after",toJson (path.right.map (·.pc)))]))]

private def suspendedInput (a : Image) (i : Nat) : Context.Suspended → Json
  | .known n f => variableInput a i n f
  | .present n => Json.mkObj [
      ("slot",toJson n),("property",.str "present"),("theorem",.str "Site.Exec.Stack.FrameShape.available")]

private def hoistClaim (a : Image) (i : Nat) (q : Exec.Hoist.Cut) (rs : List Context.Suspended) :=
  let sources := rs.map (suspendedInput a i)
  let source := match sources with
    | [] => Json.null
    | [s] => s
    | _ => toJson sources
  let needs := (q.read.key.required a.pool (Exec.atIndex a i)).getD []
  [("contract",.str "stable-read"), ("input",source), ("saved_values",toJson q.read.key.items.length),
    ("operands",toJson ((q.read.key.code 0).map (·.opcode))),
    ("requires",toJson (Exec.Elision.name :: needs)),
    ("early",.str (if q.read.earlyLeft then "before" else "after")),
    ("tests",toJson ((q.tree.polls true).zip (q.tree.polls false))),
    ("poll_delivery",.str "paired"), ("exits",toJson (q.tree.exits q.read)),
    ("theorem",.str "Site.Exec.Hoist.sound")]

private def earlier (args : List String) (a : Image) (i : Nat) : PreviousDemand → List (String × Json)
  | .inl c =>
    [("contract",.str "return-guards"),
     ("postcondition",toJson (skipClause c)),
     ("left",toJson (c.left.map Predicate.Jump.name)),("right",toJson (c.right.map Predicate.Jump.name))]
  | .inr (.inr other) => previous a i other
  | .inr (.inl (.hoist c rs)) => hoistClaim a i c rs
  | .inr (.inl (.decision d)) => conditionalClaim d Json.null
  | .inr (.inl (.decisionSlot d _ n f)) => conditionalClaim d (variableInput a i n f)
  | .inr (.inl (.again (.literal src _))) =>
    [("contract",.str "exact-boolean"),("requires",toJson [src.condition]),
     ("postcondition",.str "true or false on normal return")]
  | .inr (.inl (.again (.read q))) =>
    [("contract",.str "replay-on-truthy-arm"),("direct",toJson (Exec.Repeat.direct q)),
     ("requires",toJson (Exec.Repeat.required args a.pool (Exec.atIndex a i) q)),
     ("postcondition",Json.null)]
  | .inr (.inl (.operation q)) => repeatedClaim args a i q Json.null
  | .inr (.inl (.variable q n f)) => repeatedClaim args a i q (variableInput a i n f)

private abbrev OtherInputs := Context.Suffix ⊕ Delivery.Demand ⊕ PreviousDemand
private abbrev PriorDemand := Indexing.Demand ⊕ List Context.IntegerInput ⊕ OtherInputs

private def otherInputs (args : List String) (a : Image) (i : Nat) : OtherInputs → List (String × Json)
  | .inl s =>
    let following := match s.following with
      | none => Json.null
      | some (n,r) => value a i (.slot n r)
    [("contract",.str "string-concatenation"),("input",value a i s.value),
      ("trailing",.bool true),("temporary",.bool s.following.isSome),("following",following),
      ("copied",.bool (s.literal.opcode == "dupstring")),
      ("protected",toJson (s.expression.map (·.opcode)))]
  | .inr (.inr d) => earlier args a i d
  | .inr (.inl d) =>
    let c := d.change
    let fromCall := match c.info.basis with
      | .returned name => some name
      | .dispatch sig => some sig.name
      | _ => none
    [("contract",.str "identity"),("class",.str c.info.type),("operands",toJson (d.proof.map (originAt a i))),
      ("producer",.str c.load.opcode),("method",toJson fromCall),("requires",toJson c.requires),
      ("left",toJson (c.left.flatMap Identity.Piece.code |>.map (·.opcode))),
      ("right",toJson (c.right.flatMap Identity.Piece.code |>.map (·.opcode)))]

private def integerInput (a : Image) (i : Nat) (r : Context.IntegerInput) : List (String × Json) :=
  let c := r.change
  [("input",value a i r.value),("literal",toJson (Exchange.immediate a.pool c.literal)),
    ("literal_first",.bool (!c.back)),("comparison",.str c.test.name),("flipped",.str c.test.flip.name),
    ("earlier",toJson (r.earlier.map (·.opcode))),("protected",toJson (c.expression.map (·.opcode)))]

private def priorInputs (args : List String) (a : Image) (i : Nat) : PriorDemand → List (String × Json)
  | .inl d =>
    let q := d.change
    let recv := match d.input with
      | .subject _ _ => Json.mkObj [("self",.bool true)]
      | .source src => operand a i src
    let more := match q.start with
      | .item => []
      | .range _ x incl => [("start",toJson x),("inclusive",.bool incl)]
    [("contract",.str "array-index"),("receiver",recv),("subtract",toJson q.k),
      ("measure",toJson (producer a.pool (Exec.atIndex a i) q.lengthOp)),
      ("pure",toJson ((q.receiver.names a.pool (Exec.atIndex a i)).getD []))] ++ more
  | .inr (.inl (r :: more)) =>
    [("contract",.str "integer-order"),
      ("nested",toJson (more.map fun later => Json.mkObj (integerInput a i later)))] ++ integerInput a i r
  | .inr (.inl []) => []
  | .inr (.inr d) => otherInputs args a i d

private abbrev Demand := Pieces.Change ⊕ PriorDemand

private def required (args : List String) (a : Image) (i : Nat) : Demand → List (String × Json)
  | .inl q =>
    let holes := q.before.filterMap fun x => match x with
      | .dynamic ops => some (ops.map (·.opcode))
      | _ => none
    [("contract",.str "literal-interpolation"),("retained",toJson holes),
      ("removed_conversions",toJson (Pieces.renderedCount q.before - Pieces.renderedCount q.after.parts)),
      ("before_parts",toJson q.before.length),("after_parts",toJson q.after.parts.length)]
  | .inr d => priorInputs args a i d

private def claimsFor (args : List String) (a : Image) (items : List (Context.Claim Demand)) :=
  items.map fun c => Json.mkObj
    ([("body",toJson c.index),("pc",toJson c.pc),
      ("contextual",toJson (Context.Dependencies.all.contextual [c])),
      ("entry_slots",toJson (Context.Dependencies.all.inputs [c]))] ++ required args a c.index c.demand)

-- This diagnostic actually runs the positional binder, so that a
-- statement about initialised locals cannot silently use an unsupported
-- parameter layout. A block is observed after argument destructuring.
private def binding (b : Body) : String := Id.run do
  let sig := Exec.signature b
  if sig.1[0]? == some 2 then return "block"
  let some lead := sig.1[3]? | return "raw"
  if lead > sig.2 then return "raw"
  let router : Router Unit := {array := fun _ _ => some (0,())}
  if (bindMethod router sig (List.replicate lead .nil) ()).isSome then return "positional"
  return "raw"

private def projection (b : Body) (items : List (Context.Claim Demand)) :=
  Json.mkObj [("slots",toJson (Context.Dependencies.all.inputs items)),
    ("contextual",toJson (Context.Dependencies.all.contextual items)),
    ("binding",.str (binding b)),("nil_slots",toJson (Context.Dependencies.all.fixed b items)),
    ("arguments",toJson (Context.Dependencies.all.required b items))]

def summary (args : List String) (a : Image) (maps : Exec.Maps) (root : Nat)
    (jump : Bool := false) (branch : Bool := false) : Json := Id.run do
  let some items := Context.all.analyze args a maps root | return .null
  let claims := claimsFor args a items
  let theoremName := if branch then "Site.Exec.Elision.file" else if jump then "Site.Exec.Jumps.file" else "Site.Exec.Stack.Context.Scheme.binary"
  return Json.mkObj [("theorem",.str theoremName),
    ("scope",toJson (Scope.scope a root)), ("claims",toJson claims),
    ("inputs",projection (Exec.atIndex a root) items)]

-- The complete certificate includes unchanged owners of changed handlers.
-- For compact output print these separately from the changed body reports.
def file (args : List String) (a b : Image) (maps : Exec.Maps)
    (jump : Option Exec.Jumps.Masks := none) (prior : Option Exec.Jumps.Masks := none) : Json := Id.run do
  if prior.isSome && !(List.range a.bodies.size).all (Exec.Jumps.scopeOK a) then return .null
  if jump.isSome && !(List.range b.bodies.size).all (Exec.Jumps.scopeOK b) then return .null
  let mut quiet := #[]
  let mut count := 0
  let some rows := Context.all.inventory args a maps | return .null
  let mut inherited := #[]
  let mut starts := 0
  let mut inputs := #[]
  for (claims,i) in rows.zipIdx do
    let x := Exec.atIndex a i
    let y := Exec.atIndex b i
    let pcs := ((0,0) :: (Exec.entries x).zip (Exec.entries y)).eraseDups
    starts := starts + pcs.length
    if !(Context.Dependencies.all.keys claims).isEmpty then
      inputs := inputs.push (Json.mkObj [("index",toJson i),("label",toJson (label a.pool x)),
        ("entries",toJson pcs),("inputs",projection x claims)])
    let checks := (jump.map fun masks => Exec.Jumps.sites b masks i).getD []
    let checksBefore := (prior.map fun masks => Exec.Jumps.sites a masks i).getD []
    let marked := !checks.isEmpty || !checksBefore.isEmpty
    if marked then
      let sites := if prior.isSome then [("before",toJson checksBefore),("after",toJson checks)]
        else [("sites",toJson checks)]
      quiet := quiet.push (Json.mkObj <| [("index",toJson i),
        ("quiet_frames",toJson ((checksBefore ++ checks).map Prod.fst).eraseDups)] ++ sites)
    if !claims.isEmpty || marked then count := count + 1
    if (!claims.isEmpty || marked) && x = y then
      inherited := inherited.push (Json.mkObj [("index",toJson i),("label",toJson (label a.pool x)),
        ("scope",toJson (Scope.scope a i)),("entries",toJson pcs),
        ("claims",toJson (claimsFor args a claims))])
  let cert : List (String × Json) := if prior.isSome then
    [("theorem",.str "Site.Exec.Elision.file"),("projection",.str "Site.Exec.Elision.projection"),
      ("quiet_at_entry",.arr quiet)]
    else if jump.isSome then
    [("theorem",.str "Site.Exec.Jumps.file"),("projection",.str "Site.Exec.Jumps.projection"),
      ("quiet_at_entry",.arr quiet)]
    else [("theorem",.str "Site.Exec.Stack.Context.Scheme.file"),
      ("projection",.str "Site.Exec.Stack.Context.Dependencies.file")]
  return Json.mkObj <| cert ++ [("input_dependent",.arr inputs),
    ("bodies",toJson rows.length),("entries",toJson starts),
    ("with_conditions",toJson count),("inherited",.arr inherited)]

end ContractsReport

private def omittedPoll (b : Body) (left : Bool) (plan : Exec.Plan) (pc : Nat) : Option (Nat × Json) := do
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

private def describe (m : Nat) (args : List String) (a b : Image) : Option Json := do
  let direct := m != Exec.Jumps.mode && Exec.check m args a b
  let plain := direct && Exec.Stack.Compatibility.approved args a (Exec.plans m args a b)
  let forward := !direct && Exec.Jumps.accept m args a b &&
    Exec.Stack.Compatibility.approved args a (Exec.Jumps.maps m args a b)
  let branch := !plain && !forward && Exec.Elision.accept m args a b
  guard (plain || forward || branch)
  let jump := forward || branch
  let prior := if branch then some (Exec.Elision.leftMask m args a b) else none
  let extra := if branch then some (Exec.Elision.rightMask m args a b)
    else if forward then some (Exec.Jumps.mask m args a b) else none
  let maps := if branch then Exec.Elision.maps m args a b
    else if forward then Exec.Jumps.maps m args a b else Exec.plans m args a b
  let owedBefore := if branch then some (Exec.Elision.leftDue m args a b) else prior
  let owedAfter := if branch then some (Exec.Elision.rightDue m args a b) else extra
  let file := ContractsReport.file args a b maps owedAfter owedBefore
  let mut bodies := #[]
  for ((x,y),i) in (a.bodies.zip b.bodies).toList.zipIdx do
    if x = y then continue
    let plan := maps i
    let reassigned ← if x.frame.states = y.frame.states then pure [] else do
      guard (jump && Exec.Reassignment.row args a b i)
      let slots ← (Exec.Reassignment.changes x y).mapM fun j => do
        let sym ← a.pool[← x.frame.locals[j]?]?
        return Json.mkObj [("slot",toJson j),("name",toJson (String.fromUTF8? sym.bytes)),
          ("before",toJson (Exec.Reassignment.flag x j)),("after",toJson (Exec.Reassignment.flag y j)),
          ("stores",toJson [Exec.Reassignment.stores x j,Exec.Reassignment.stores y j])]
      pure [Json.mkObj [("theorem",.str "Site.Exec.Reassignment.observed"),
        ("requires",toJson [Exec.Reassignment.name]),("locals",toJson slots)]]
    let before ← ((owedBefore.map (· i)).getD []).mapM (omittedPoll x true plan)
    let after ← ((owedAfter.map (· i)).getD []).mapM (omittedPoll y false plan)
    let omitted := before ++ after
    let matched := plan.filterMap fun t => do
      let old ← Exec.Elision.aligned true t
      let current ← Exec.Elision.aligned false t
      return Json.mkObj [("before",toJson old),("after",toJson current),
        ("theorem",.str "Site.Exec.Elision.togetherPoll"),("interrupt",.str "same post-pop state")]
    -- A branch with synchronized polls can have no quiet obligations.
    let projected := !omitted.isEmpty || plan.any (Exec.Elision.fork ·.part)
    let hints ← if !projected then do
      let cert ← pair m args a.pool x y
      guard (Exec.Index.validate m args a.pool x y plan)
      pure cert.hints
    else pure []
    let exits := plan.filterMap fun t => match t.part with
      | .terminal _ => some [t.x,t.y]
      | _ => none
    let rules := if !projected then
        (hints.filter fun h => match h with
          | .terminal _ => false
          | _ => true).map Hint.mode
      else (plan.filterMap fun t => match t.part with
        | .read .. => some Reads.mode
        | part => if (Exec.Jumps.stopsAt part).isSome then some (Exec.Jumps.families part) else none)
        ++ omitted.map Prod.fst
    let obligations := plan.filterMap (obligation args a i x y) ++ omitted.map Prod.snd
    guard (obligations.length == rules.length)
    let nested := (if projected then (plan.map fun t => match t.part with
        | .law _ (.exchange g) .. => g.changes.length - 1
        | _ => 0).sum else 0) + (hints.map fun
      | .edit ⟨_,.exchange g⟩ => g.changes.length - 1
      | .edit e => if e.rule.old.any (·.opcode == "checked-value") then 1 else 0
      | _ => 0).sum
    let exceptions := !jump && rules.contains 64 && Exec.Stack.Exceptions.check args a maps i
    bodies := bodies.push <| Json.mkObj [
      ("entry",if jump && file == .null then .null else ContractsReport.summary args a maps i jump branch),
      ("exception_entry",if exceptions then .str "Site.Exec.Stack.Exceptions.binary" else .null),
      ("index",toJson i), ("label",toJson (label a.pool x)), ("rules",toJson rules),
      ("nested",toJson nested), ("word_pairs",toJson plan.length),("terminal_pairs",toJson exits),
      ("paired_polls",toJson matched),
      ("entries",toJson ((Exec.entries x).zip (Exec.entries y))),
      ("frame_conditions",toJson reassigned),("on_each_visit",toJson obligations), ("integer_entry",if jump then .null else integerEntry m args a b i),
      ("branch",.bool (x.code.any (·.dest.isSome))), ("size_changed",.bool (x.size != y.size)),
      ("handlers",.bool (!x.frame.handlers.isEmpty)), ("optional",.bool (!x.frame.optional.isEmpty))]
  if jump then
    return Json.mkObj [("bodies",.arr bodies),("file_entry",file),
      ("conditional",.str (if branch then "Site.Exec.Elision.binary" else "Site.Exec.Jumps.binary")),
      ("poll_projection",.str (if branch then "Site.Exec.Elision.Matched.onlyPoll" else "Site.Exec.Jumps.Matched.onlyPoll")),
      ("observes",toJson ["outcome","locals","self","stack","world","retained-poll-inputs",
                          "handler-entries","frame-unwind","routed-calls","divergence"])]
  let single := (Composition.locate a b).bind (Composition.certifySite args a b)
  let uniform := Exec.Stack.Uniform.covers args a (Exec.plans m args a b)
  let ordinary := Exec.Stack.Standard.only m args
  let shared := Exec.Stack.Shared.covers a (Exec.plans m args a b)
  let typed := Exec.Stack.Typed.covers args a (Exec.plans m args a b)
  let getters := Exec.Stack.Getters.covers args a (Exec.plans m args a b)
  return Json.mkObj [("ordinary",if ordinary then .str "Site.Exec.Stack.Standard.binary" else .null),
    ("shared",if shared then .str "Site.Exec.Stack.Shared.binary" else .null),
    ("typed",if typed then .str "Site.Exec.Stack.Typed.binary" else .null),
    ("getters",if getters then .str "Site.Exec.Stack.Getters.binary" else .null),
    ("dispatch",if m == 131072 then .str "Site.Exec.Stack.Dispatch.binary" else .null),
    ("uniform",if uniform then .str "Site.Exec.Stack.Uniform.binary" else .null),
    ("bodies",.arr bodies), ("composition",.bool single.isSome),
    ("file_entry",file),
    ("conditional",.str "Site.Exec.Stack.binary"), ("sources",.str "Site.Exec.Stack.Local.binary"),
    ("observes",toJson ["outcome","locals","self","stack","world","poll-inputs",
                         "handler-entries","frame-unwind","routed-calls","divergence"])]

def main (argv : List String) : IO Unit := do
  let dir :: args := argv | throw <| IO.userError "missing IBF directory"
  for row in (← IO.FS.readFile (dir ++ "/pairs")).splitOn "\n" do
    if row.isEmpty then continue
    let [flag,left,right] := row.splitOn " " | throw <| IO.userError "invalid pair"
    let some m := flag.toNat? | throw <| IO.userError "invalid mode"
    let .ok (some (a,b)) := Site.readPair args (← Observation.input (dir ++ "/" ++ left))
        (← Observation.input (dir ++ "/" ++ right)) | throw <| IO.userError (left ++ " / " ++ right)
    let some report := describe m args a b | throw <| IO.userError s!"inventory failed: {row}"
    IO.println report.compress
