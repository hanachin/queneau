import SiteGuard

/-! Decide when a chain of pure Ruby predicates can be replaced in a
    particular continuation. We check the actual use, including which
    edge performs an interrupt check. A boolean result never stands in
    for an arbitrary truthy *value*. -/
namespace Site
open Flow Flow.Machine

def plain (op : String) (event : Nat := 0) : Label := ⟨op,event,[]⟩
def word (op : String) (i : Nat) (event : Nat := 0) : Label := ⟨op,event,[.word i]⟩
def send (name : String) (argc : Nat) (flags : Nat := 16) : Label :=
  ⟨"send",0,[.call (atomId (symbol name) + 1) flags argc [],.word 0]⟩

namespace Predicate

inductive Unary where
  | negate | nilTest | eqNil | caseNil | neNil
  deriving DecidableEq, Repr

def Unary.name : Unary → String
  | .negate => "!"
  | .nilTest => "nil?"
  | .eqNil => "=="
  | .caseNil => "==="
  | .neNil => "!="

def Unary.binary : Unary → Bool
  | .negate | .nilTest => false
  | _ => true

def Unary.call (u : Unary) := send u.name (if u.binary then 1 else 0)

def Unary.code (u : Unary) : List Label :=
  if u.binary then [plain "putnil",u.call] else [u.call]

def Unary.test : Unary → Value → Bool
  | .negate,v => !v.truth
  | .neNil,v => decide (v ≠ .nil)
  | _,v => decide (v = .nil)

def apply : List Unary → Value → Value
  | [],v => v
  | u :: rest,v => apply rest (.bool (u.test v))

inductive Jump where
  | ifTrue | ifFalse | ifNil
  deriving DecidableEq, Repr

def Jump.name : Jump → String
  | .ifTrue => "branchif"
  | .ifFalse => "branchunless"
  | .ifNil => "branchnil"

inductive Use where
  | value
  | discard
  | test (j : Jump)
  deriving DecidableEq, Repr

-- MRI polls before dropping the branch operand. A taken branch
-- exposes that operand, while the untaken edge discards it silently.
-- In particular a nil and a false need not have the same observation.
def observe : Use → Value → Option Value
  | .value,v => some v
  | .discard,_ => none
  | .test j,v => if branch j.name v then some v else none

inductive Consumer where
  | value
  | discard
  | test (left right : Jump)
  deriving DecidableEq, Repr

def Consumer.views : Consumer → Use × Use
  | .value => (.value,.value)
  | .discard => (.discard,.discard)
  | .test x y => (.test x,.test y)

-- Only an instruction consumed on both sides can restrict the input.
-- A literal needs no protocol. A send needs its exact name and the
-- corresponding successful-return contract.
inductive Source where
  | any
  | literal (load : Label) (v : Value)
  | returned (call : Label) (name : String) (given : Contracts.Return)
  deriving DecidableEq

def Source.code : Source → List Label
  | .any => []
  | .literal l _ | .returned l .. => [l]

def loaded (p : Pool) (l : Label) : Option Value :=
  match l.opcode, l.operands with
  | "putnil", [] => some .nil
  | "putobject", [.word id] => Flow.Machine.literal p id
  | _ , _ => none

def Source.permitted (m : Nat) (args : List String) (p : Pool) : Source → Bool
  | .any => true
  | .literal l v => decide (loaded p l = some v)
  | .returned l name given => m == 4096 &&
      decide ((name,given) ∈ args.filterMap ReturnLaw.parse) && ReturnLaw.matchesCall p name l

def Source.admits : Source → Value → Prop
  | .any,_ => True
  | .literal _ t,v => v = t
  | .returned _ _ given,v => given.info.ok v

instance (src : Source) (v : Value) : Decidable (src.admits v) := by
  cases src <;> simp only [Source.admits,Facts.Info.ok] <;> infer_instance

structure Change where
  left : List Unary
  right : List Unary
  consumer : Consumer
  source : Source := .any
  deriving DecidableEq

def Change.same (c : Change) (v : Value) :=
  observe c.consumer.views.1 (apply c.left v) = observe c.consumer.views.2 (apply c.right v)

-- Both sides must advance, even on an unbounded loop. A consumer
-- supplies the necessary step if either side has no predicates.
def Change.progress (c : Change) :=
  (c.consumer = .value → c.left ≠ [] ∧ c.right ≠ []) ∧
  c.left ≠ c.right

instance (c : Change) : Decidable c.progress := by unfold Change.progress; infer_instance

private def sample : Value → Value
  | .nil => .nil
  | .bool false => .bool false
  | _ => .integer 0

private def inputs : Source → List Value
  | .literal _ v => [v]
  | _ => [.nil,.bool false,.integer 0]

def Change.valid (c : Change) : Bool :=
  decide c.progress && (inputs c.source).all fun v =>
    decide (c.source.admits v →
      observe c.consumer.views.1 (apply c.left v) = observe c.consumer.views.2 (apply c.right v))

private theorem admitted {source : Source} {v : Value} (ok : source.admits v) :
    (v ∈ inputs source) ∨ (sample v ∈ inputs source ∧ source.admits (sample v)) := by
  cases source with
  | literal => exact .inl (by simp [inputs,show v = _ from ok])
  | any =>
    right
    rcases v with _ | ⟨_ | _⟩ | _ | _ <;> simp [sample,inputs,Source.admits]
  | returned =>
    right
    rcases v with _ | ⟨_ | _⟩ | _ | _ <;>
      simp [sample,inputs,Source.admits,Facts.Info.ok] at ok ⊢ <;> assumption

private theorem test_sample (u : Unary) (v : Value) : u.test (sample v) = u.test v := by
  cases u <;> rcases v with _ | ⟨_ | _⟩ | _ | _ <;> rfl

-- The representative 0 stands for an arbitrary truthy value. Replace
-- it with the original input when it survives on the observed stack.
private def restore (v : Value) : Value → Value
  | .integer _ => v
  | w => w

private theorem boolean (xs : List Unary) (b : Bool) :
    ∃ t, Predicate.apply xs (.bool b) = .bool t := by
  induction xs generalizing b with
  | nil => exact ⟨_,rfl⟩
  | cons _ _ ih => exact ih _

private theorem use_sample (o : Use) (us : List Unary) (v : Value) :
    (observe o (apply us (sample v))).map (restore v) = observe o (apply us v) := by
  cases us with
  | cons u tail =>
    obtain ⟨b,eq⟩ := boolean tail (u.test v)
    simp only [apply,test_sample,eq]
    cases o with
    | test => simp only [observe]; split <;> rfl
    | _ => rfl
  | nil =>
    cases o with
    | value => rcases v with _ | ⟨_ | _⟩ | _ | _ <;> rfl
    | discard => rfl
    | test j =>
      cases j <;> rcases v with _ | ⟨_ | _⟩ | _ | _ <;> rfl

theorem checked {c : Change} (ok : c.valid) : c.progress ∧ ∀ v, c.source.admits v → c.same v := by
  simp only [Change.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1,?_⟩
  intro v hv
  rcases admitted hv with mem | ⟨mem,ha⟩
  · exact ok.2 _ mem hv
  unfold Change.same
  rw [← use_sample _ _ v,← use_sample _ _ v]
  exact congrArg (Option.map (restore v)) (ok.2 _ mem ha)

end Predicate
end Site

namespace Site.Predicate
open Flow

def Unary.flag : Unary → Nat
  | .negate => 32768
  | _ => 65536

def Unary.assumption : Unary → String
  | .negate => "boolean-negation"
  | _ => "nil-comparison"

def Change.used (c : Change) : Nat :=
  let base := match c.source with | .returned .. => 32 | _ => 0
  (c.left ++ c.right).foldl (fun z u => z ||| u.flag) base

def Change.permitted (c : Change) (m : Nat) (args : List String) (p : Pool) :=
  c.source.permitted m args p && (c.left ++ c.right).all fun u => (m == 4096 || m == u.flag) && args.contains u.assumption &&
    decide (p[atomId (symbol u.name)]? = some (symbol u.name))

def Use.last : Use → List Label
  | .value => []
  | .discard => [plain "pop"]
  | .test j => [plain j.name]

def words (xs : List Unary) (o : Use) := xs.flatMap Unary.code ++ o.last

def Consumer.mark : Consumer → Marker
  | .test .. => .conditional
  | _ => .site

structure SiteAt where
  start : Nat
  change : Change

def SiteAt.old (e : SiteAt) := e.change.source.code ++ words e.change.left e.change.consumer.views.1
def SiteAt.new (e : SiteAt) := e.change.source.code ++ words e.change.right e.change.consumer.views.2

def SiteAt.check (e : SiteAt) (m : Nat) (args : List String) (p : Pool) (a b : Body) :=
  e.change.valid && e.change.permitted m args p &&
    decide ((a.code.extract e.start (e.start + e.old.length)).toList.map Op.label = e.old) &&
    decide ((b.code.extract e.start (e.start + e.new.length)).toList.map Op.label = e.new)

-- Only a search heuristic. A certificate has to replay every original
-- label, address, exit, primitive and branch again in BodyPredicate.
private def scan (xs : Array Op) : Nat → Nat → List Unary × Nat
  | 0,j => ([],j)
  | budget+1,j => Id.run do
    let some l := xs[j]? | return ([],j)
    let binary := decide (l.label = plain "putnil")
    let last := j + (if binary then 1 else 0)
    let some target := xs[last]? | return ([],j)
    let candidates : List Unary := if binary then [.eqNil,.caseNil,.neNil] else [.negate,.nilTest]
    let some u := candidates.find? (fun u => decide (target.label = u.call)) | return ([],j)
    let (rest,k) := scan xs budget (last+1)
    return (u::rest,k)

private def jump (op : Op) : Option Jump :=
  [Jump.ifTrue,.ifFalse,.ifNil].find? fun j => decide (op.label = plain j.name)

private def locate (a b : Body) (j : Nat) (src : Source) : Option SiteAt := do
  let start := j - src.code.length
  let (xs,l) := scan a.code 32 j
  let (ys,r) := scan b.code 32 j
  if xs.isEmpty && ys.isEmpty then none
  if (Change.mk xs ys .value src).valid then return ⟨start,xs,ys,.value,src⟩
  let x ← a.code[l]?
  let y ← b.code[r]?
  if x.label = plain "pop" ∧ y.label = plain "pop" then return ⟨start,xs,ys,.discard,src⟩
  return ⟨start,xs,ys,.test (← jump x) (← jump y),src⟩

private def sources (args : List String) (p : Pool) (a : Body) (i : Nat) : List Source :=
  .any :: (Id.run do
    if i == 0 then return []
    let some op := a.code[i-1]? | return []
    if let some v := loaded p op.label then return [.literal op.label v]
    return (args.filterMap ReturnLaw.parse).filterMap fun (name,given) =>
      if ReturnLaw.matchesCall p name op.label then some (.returned op.label name given) else none)

def search (m : Nat) (args : List String) (p : Pool) (a b : Body) (j : Nat) : Option SiteAt := do
  guard ([32768,65536,4096].contains m &&
    (args.contains "boolean-negation" || args.contains "nil-comparison"))
  for i in [j,j-1] do
    for src in sources args p a i do
      if let some e := locate a b i src then
        if e.check m args p a b then return e
  none

end Site.Predicate
