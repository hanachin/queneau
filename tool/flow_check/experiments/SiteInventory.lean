import BodyInputs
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
  | .number load _ => load[0]?.bind (producer p x)
  | .reversed l .. | .slice (.dynamic l) => producer p x l
  | .exception load _ => load[1]?.bind (pathName p x)
  | .leading _ v _ | .trailing v .. => v.back?.bind (producer p x)
  | _ => none

private def name : Rule → String
  | .exception .. => "exception-construction"
  | .number .. | .reversed .. => "numeric-predicates"
  | .leading .. | .trailing .. => "string-concatenation"
  | .aliasRead (.programName _) _ => "program-name-alias"
  | .aliasRead .hashKey _ => "hash-key-alias"
  | .slice .. => "endless-slice"

-- With no sends routed into other ISeqs, identify the original input
-- required by this comparison. The theorem is conditional on its type.
private def origin (a : Image) (i : Nat) (t : Exec.Point) : Json :=
  let info := fun (pc : Nat) (n : Option Nat) =>
    let arg := n.bind fun k => Exec.Stack.Local.choice a i k pc (fun _ => true)
    let via := match n,arg with
      | none,_ => none
      | some _,none => some "read"
      | some k,some _ =>
        some (if (Exec.Stack.Local.parameter a i k).isSome then "formal" else "flow")
    [("argument",toJson arg), ("via",toJson via)]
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

-- Report which supplied declarations are needed by this specific site,
-- without attributing unrelated file-wide assumptions to it.
private def obligation (args : List String) (a : Image) (i : Nat) (x y : Body) (t : Exec.Point) :
    Option Json := do
  let p := a.pool
  let (u,v,mode,source,declared) ← match t.part with
    | .same | .endPC => none
    | .law _ rule u v =>
      let required := args.filter fun arg => !authorized (args.erase arg) p x rule
      pure (u,v,rule.mode,subject p x rule,name rule :: required)
    | .guard kind g h u v => do
      let q ← Guard.proveGraphs args p g h
      let source := q.need.bind fun c => producer p x c.label
      let required := args.filter fun arg => (Guard.proveGraphs (args.erase arg) p g h).isNone
      pure (u,v,kind,source,required)
  return Json.mkObj [("before",toJson [t.x,u]), ("after",toJson [t.y,v]),
    ("numeric_source",origin a i t), ("rule",toJson mode), ("subject",toJson source), ("requires",toJson declared),
    ("active",toJson ((Exec.active x u).map Exec.Handler.kind)),
    ("resume",toJson (((Exec.active x u).zip (Exec.active y v)).map fun (l,r) => [l.cont,r.cont]))]

private def describe (m : Nat) (args : List String) (a b : Image) : Option Json := do
  guard (Exec.check m args a b)
  let mut bodies := #[]
  for ((x,y),i) in (a.bodies.zip b.bodies).toList.zipIdx do
    if x = y then continue
    let cert ← pair m args a.pool x y
    let plan ← Exec.schedule x y cert.hints
    guard (Exec.Index.validate m args a.pool x y plan)
    let rules := cert.hints.map Hint.mode
    let obligations := plan.filterMap (obligation args a i x y)
    guard (obligations.length == rules.length)
    let nested := cert.hints.countP fun
      | .edit e => e.rule.old.any (·.opcode == "checked-value")
      | _ => false
    bodies := bodies.push <| Json.mkObj [
      ("index",toJson i), ("label",toJson (label a.pool x)), ("rules",toJson rules),
      ("nested",toJson nested), ("word_pairs",toJson plan.length),
      ("entries",toJson ((Exec.entries x).zip (Exec.entries y))),
      ("on_each_visit",toJson obligations),
      ("branch",.bool (x.code.any (·.dest.isSome))), ("size_changed",.bool (x.size != y.size)),
      ("handlers",.bool (!x.frame.handlers.isEmpty)), ("optional",.bool (!x.frame.optional.isEmpty))]
  let single := (Composition.locate a b).bind (Composition.certifySite args a b)
  return Json.mkObj [("bodies",.arr bodies), ("composition",.bool single.isSome),
    ("conditional",.str "Site.Exec.Stack.binary"), ("sources",.str "Site.Exec.Stack.Local.binary"),
    ("observes",toJson ["outcome","locals","self","stack","world","poll-inputs",
                         "handler-entries","frame-unwind","routed-calls","divergence"])]

def main (argv : List String) : IO Unit := do
  let dir :: args := argv | throw <| IO.userError "missing IBF directory"
  for row in (← IO.FS.readFile (dir ++ "/pairs")).splitOn "\n" do
    if row.isEmpty then continue
    let [flag,left,right] := row.splitOn " " | throw <| IO.userError "invalid pair"
    let some m := flag.toNat? | throw <| IO.userError "invalid mode"
    let .ok (some a) := Site.read (← Observation.input (dir ++ "/" ++ left)) | throw <| IO.userError left
    let .ok (some b) := Site.read (← Observation.input (dir ++ "/" ++ right)) | throw <| IO.userError right
    let some report := describe m args a b | throw <| IO.userError s!"inventory failed: {row}"
    IO.println report.compress
