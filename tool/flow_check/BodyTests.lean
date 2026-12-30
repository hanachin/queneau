import BodyCompatibility
import JumpEntry
import BranchDecision
import BodyRoutes
import BodyRequirements
import BodyFile
import BodyStandard
import BodyReadRuntime
import BodyProjection
import BodySelected

/-! Word-PC and execution controls. Mutate the target *after* the search.
    No malformed example is passed to MRI. -/
namespace BodyTests
open Flow Flow.Machine Site Site.Exec

#guard IBF.handlerBounds 6 38 5 5 30 12 38
#guard !IBF.handlerBounds 6 38 5 3 30 12 38
#guard !IBF.handlerBounds 6 38 0 5 30 12 38
#guard !IBF.handlerBounds 6 38 5 5 39 12 38
#guard orderedHandlers [5,5,0,26,38,1,5,5,16,34,38,1]
#guard !orderedHandlers [5,5,0,26,38,1,5,5,30,12,38,1,5,5,16,34,38,1]

private def pool := atoms ++ #[symbol "n",symbol "condition"]
private def args := ["numeric-predicates","number:n"]

private def optional (v : Nat) : ByteArray :=
  ⟨#[0,0,0,0,0,0,0,0,v.toUInt8,0,0,0,0,0,0,0]⟩

private def frame (stop alternative resume : Nat) : IBF.Frame :=
  ⟨(Array.replicate 20 0).setIfInBounds 19 2,optional alternative,#[],.empty,
    #[atoms.size+1,atoms.size],.empty,#[1,3,0,stop,resume,0,0,7,stop,resume,0,0],#[],#[]⟩

private def flag := word "getlocal_WC_0" 4
private def load := word "getlocal_WC_0" 3
private def zero := plain "putobject_INT2FIX_0_"

private def a : Body :=
  ⟨#[],frame 10 12 18,#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 12⟩,
    ⟨load,4,none⟩,⟨zero,6,none⟩,⟨send ">" 1,7,none⟩,⟨plain "jump",10,some 18⟩,
    ⟨load,12,none⟩,⟨zero,14,none⟩,⟨send "<" 1,15,none⟩,⟨plain "leave",18,none⟩],19⟩

private def b : Body :=
  ⟨#[],frame 9 11 16,#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 11⟩,
    ⟨load,4,none⟩,⟨send "positive?" 0,6,none⟩,⟨plain "jump",9,some 16⟩,
    ⟨load,11,none⟩,⟨send "negative?" 0,13,none⟩,⟨plain "leave",16,none⟩],17⟩

private def plan : Plan :=
  ((Site.pair 128 args pool a b).bind fun cert => schedule a b cert.hints).getD []

private def check (rhs : Body) (w := plan) := Exec.validate 128 args pool a rhs w
private def set (i : Nat) (op : Op) := {b with code := b.code.setIfInBounds i op}
private def change (i v : Nat) :=
  {b with frame := {b.frame with handlers := b.frame.handlers.setIfInBounds i v}}

#guard check b
#guard Exec.Index.validate 128 args pool a b plan
#guard !Exec.Index.validate 128 args pool a (set 1 ⟨plain "branchunless",2,some 13⟩) plan
#guard entries a == [0,12] && entries b == [0,11]
#guard link plan 10 9 && link plan 18 16 && !link plan 7 6
#guard !Exec.validate 128 ["numeric-predicates"] pool a b plan
#guard !Exec.validate 4096 ["number:n"] pool a b plan
#guard !check (set 1 ⟨plain "branchunless",2,some 13⟩) -- a different valid entry
#guard !check (set 1 ⟨plain "branchunless",2,some 14⟩) -- an operand
#guard !check (set 4 ⟨plain "jump",9,some 11⟩)
#guard !check (set 6 ⟨send "positive?" 0,13,none⟩)
#guard !check (set 7 ⟨send "new" 0,16,none⟩)
#guard !check {b with frame := {b.frame with optional := optional 13}}
#guard !check {b with frame := {b.frame with metadata := b.frame.metadata.setIfInBounds 3 2}}
#guard !check {b with frame := {b.frame with locals := b.frame.locals.push 0}}
#guard !check {b with frame := {b.frame with optional := ⟨#[0]⟩}}
#guard !check (change 0 2) -- another handler
#guard !check (change 1 5) -- ensure in place of rescue
#guard !check (change 3 8) -- interior of a call
#guard !check (change 4 11) -- wrong continuation
#guard !check (change 5 1) -- wrong stack depth
#guard !check (change 10 4) -- wrong retry
#guard !check b (plan.filter (·.x != 14))
#guard !check b (plan.map fun t => if t.x == 6 then {t with part := .same} else t)
#guard !check b (plan.map fun t => if t.x == 6 then {t with y := 13} else t)

-- A linear predecessor is only evidence when there is no second way
-- into the consumer. In particular table and argument entries count.
private def follows (body : Body) (allow := fun _ : Label => true) :=
  Stack.Origin.preceding body allow [load] 6
#guard follows a
#guard !follows {a with code := a.code.setIfInBounds 1 ⟨plain "branchunless",2,some 6⟩}
#guard !follows {a with frame := {a.frame with optional := optional 6}}
#guard !follows {a with frame := {a.frame with handlers := a.frame.handlers.setIfInBounds 4 6}}
#guard !follows a (fun l => l != load)
#guard !Stack.Origin.preceding a (fun _ => true) [flag] 6

private def formal : Body :=
  {a with frame := {a.frame with metadata := #[1,1,1,1,0,0,0], handlers := #[]}}
private def argument (x : Body) := Stack.Local.parameter (rawImage pool #[x]) 0 1
#guard argument formal == some 0
#guard argument {formal with code := formal.code.push ⟨word "setlocal_WC_0" 3,19,none⟩} == some 0
#guard (argument {formal with code := formal.code.push ⟨word "setlocal_WC_0" 4,19,none⟩}).isNone
#guard (argument {formal with code := formal.code.push ⟨⟨"setlocal",0,[.word 4,.word 0]⟩,19,none⟩}).isNone
#guard (argument {formal with frame := {formal.frame with metadata := #[1,2,1,0,1,0,0]}}).isNone
#guard (argument {formal with frame := {formal.frame with handlers := a.frame.handlers}}).isNone

-- A write on the other arm cannot reach the read at 9. Change just
-- the jump and it can. A later back edge may carry the value too.
private def splitFlow (branch := "jump") (dest := 11) : Body :=
  {formal with
    frame := {formal.frame with optional := .empty}
    code := #[⟨flag,0,none⟩,⟨plain "branchunless",2,some 9⟩,
      ⟨zero,4,none⟩,⟨word "setlocal_WC_0" 4,5,none⟩,
      ⟨plain branch,7,some dest⟩,⟨flag,9,none⟩,⟨plain "leave",11,none⟩]
    size := 12}

private def via (x : Body) (allow := fun _ : Label => true) :=
  Stack.Local.choice (rawImage pool #[x]) 0 1 9 allow
#guard (argument splitFlow).isNone
#guard via splitFlow == some 0
#guard (via (splitFlow "branchif")).isNone
#guard (via (splitFlow "branchunless")).isNone
#guard (via (splitFlow "branchnil")).isNone
#guard (via (splitFlow "jump" 9)).isNone
#guard (via (splitFlow "jump" 0)).isNone
#guard (via splitFlow (· != flag)).isNone
#guard (via {splitFlow with frame := {formal.frame with handlers := #[0,7,0,7,9,0]}}).isNone
#guard !Stack.Local.closed splitFlow (fun _ => true) 1 9 ∅
#guard !Stack.Local.closed splitFlow (fun _ => true) 1 9 (Std.HashSet.ofList [9])
#guard !Stack.Local.closed (splitFlow "jump" 0) (fun _ => true) 1 9 (Std.HashSet.ofList [0,2,9])

-- s = read; return nil unless s; s ... . The false arm's leave
-- cannot fall through, even if an interrupt raises from that leave.
private def filtered : Body :=
  {splitFlow with
    code := #[⟨plain "putself",0,none⟩,⟨send "size" 0,1,none⟩,⟨word "setlocal_WC_0" 3,4,none⟩,
      ⟨load,6,none⟩,⟨plain "branchif",8,some 12⟩,⟨plain "putnil",10,none⟩,
      ⟨plain "leave",11,none⟩,⟨load,12,none⟩,⟨plain "leave",14,none⟩]
    size := 15}

private def rhs (x : Body) (pc := 12) (allow := fun _ : Label => true) :=
  Stack.Local.assigned (rawImage pool #[x]) 0 0 pc allow
private def truth (x : Body) (pc := 12) := Stack.Local.guarded (rawImage pool #[x]) 0 0 pc (fun _ => true)
private def replace (idx : Nat) (op : Op) := {filtered with code := filtered.code.setIfInBounds idx op}

#guard rhs filtered && truth filtered
#guard Stack.Local.assignment filtered (fun _ => true) 0 ⟨word "setlocal_WC_0" 3,4,none⟩ == some (1,send "size" 0)
#guard !rhs filtered 12 (· != send "size" 0)
#guard !rhs {filtered with frame := {filtered.frame with optional := optional 4}}
#guard !rhs (replace 0 ⟨plain "jump",0,some 4⟩)
#guard !truth (replace 3 ⟨flag,6,none⟩)
#guard !truth (replace 4 ⟨plain "branchnil",8,some 12⟩)
#guard !truth (replace 4 ⟨plain "branchunless",8,some 12⟩)
#guard !truth (replace 6 ⟨plain "pop",11,none⟩)
#guard !truth {filtered with frame := {filtered.frame with handlers := #[0,7,0,8,12,0]}}
#guard !truth {filtered with frame := {filtered.frame with optional := optional 8}}
#guard !truth {filtered with
  code := filtered.code.extract 0 7 ++ #[⟨plain "putnil",12,none⟩,⟨word "setlocal_WC_0" 3,13,none⟩,
    ⟨load,15,none⟩,⟨plain "leave",17,none⟩]
  size := 18} 15

-- If raise can return, one branch bypasses the only store. Search
-- can propose a cut only with an explicit exception obligation there.
private def throwing (call := send "raise" 0 20) : Body :=
  {splitFlow with
    code := #[⟨flag,0,none⟩,⟨plain "branchif",2,some 9⟩,⟨zero,4,none⟩,
      ⟨word "setlocal_WC_0" 3,5,none⟩,⟨plain "jump",7,some 14⟩,⟨plain "putself",9,none⟩,
      ⟨call,10,none⟩,⟨plain "pop",13,none⟩,⟨load,14,none⟩,⟨plain "leave",16,none⟩]
    size := 17}

#guard !rhs throwing 14
#guard Stack.Local.assigned (rawImage pool #[throwing]) 0 0 14 (fun _ => true) Stack.Local.raiseHint
#guard (Stack.Local.ending throwing 0 14 Stack.Local.raiseHint).map Op.pc == [10]
#guard (Stack.Local.strategy (rawImage pool #[throwing (send "new" 0 20)]) 0 0 14 (fun _ => true)).isNone
#guard (Stack.Local.strategy (rawImage pool #[{throwing with
  frame := {throwing.frame with handlers := #[1,3,9,13,14,0]}}]) 0 0 14 (fun _ => true)).isNone

-- if s = read; s ... . The branch consumes the other copy.
private def duplicated : Body :=
  {filtered with
    code := #[⟨plain "putself",0,none⟩,⟨send "size" 0,1,none⟩,⟨plain "dup",4,none⟩,
      ⟨word "setlocal_WC_0" 3,5,none⟩,⟨plain "branchunless",7,some 12⟩,⟨load,9,none⟩,
      ⟨plain "leave",11,none⟩,⟨plain "putnil",12,none⟩,⟨plain "leave",13,none⟩]
    size := 14}

#guard rhs duplicated 9 && truth duplicated 9
#guard rhs duplicated 12 && !truth duplicated 12
#guard !truth {duplicated with code := duplicated.code.setIfInBounds 2 ⟨zero,4,none⟩} 9
#guard !truth {duplicated with code := duplicated.code.setIfInBounds 4 ⟨plain "branchunless",7,some 9⟩} 9
example : ¬Stack.Local.Contract (fun _ => False) false .nil := by simp [Stack.Local.Contract,Stack.Source.IsNumber]
example : Stack.Local.Contract (fun _ => False) true .nil := by
  simp [Stack.Local.Contract,Stack.Local.TrueValue,Value.truth]
example : ¬Stack.Local.Contract (fun _ => False) true (.bool true) := by
  simp [Stack.Local.Contract,Stack.Local.TrueValue,Value.truth,Stack.Source.IsNumber]

-- A sibling edit outside the handler graph adds no obligation to a
-- method entry. Any changed descendant, even an indirect one, matters.
private def both := {formal with frame := {formal.frame with metadata := #[1,1,2,2,0,0,0]}}
private def withChild (id : Nat) :=
  {both with frame := {both.frame with handlers := #[id+1,3,0,10,12,0]}}
private def family (x : Body) : Image := (rawImage pool #[x,withChild 2,both])
private def related : Maps := fun i => if i == 1 then [] else plan
#guard Stack.Formals.slots (family both) related 0 == [0]
#guard Stack.Formals.check (family both) related 0 [0]
#guard !Stack.Formals.check (family both) related 0 [1]
#guard !Stack.Formals.check (family formal) related 0 [0]
#guard !Stack.Scope.containsHandlers (family (withChild 1)) [0,1]
#guard !Stack.Scope.isolated (family (withChild 1)) related 0
#guard Stack.Scope.isolated (family (withChild 1)) (fun i => if i == 0 then plan else []) 0
#guard Stack.Scope.scope (family (withChild 0)) 0 == [0]

private def frameView : Stack.Fields.Layout :=
  ⟨[0,1,2], fun i => if i == 0 then {here := [0]} else if i == 1 then {outer := [0]} else {}⟩

#guard Stack.Fields.check (family (withChild 1)) frameView
#guard !Stack.Fields.check (family (withChild 1)) {frameView with scope := [0,1]}
#guard !Stack.Fields.check (family (withChild 1))
  {frameView with view := fun i => if i == 0 then {here := [1]} else frameView.view i}
#guard !Stack.Fields.intact frameView 1 ⟨word "setlocal_WC_1" 3,0,none⟩
#guard !Stack.Fields.intact frameView 1 ⟨⟨"setlocal",0,[.word 3,.word 1]⟩,0,none⟩
#guard !Stack.Fields.intact frameView 0 ⟨word "setlocal_WC_0" 3,0,none⟩
#guard Stack.Fields.intact frameView 1 ⟨word "setlocal_WC_1" 4,0,none⟩

private def compare := send ">" 1
private def arithmetic (l : Label) := if l = compare then some false else none
private def flags (ls : List Label) := Stack.Arguments.analyze arithmetic [1] ls

#guard flags [load,flag,plain "putself"] == some [false,true,false]
#guard flags [compare,zero,flag,flag] == some [false,true]
#guard (flags [compare,zero,load,flag]).isNone
#guard (flags [compare,zero]).isNone
#guard (flags [word "setlocal_WC_0" 4,zero]).isNone
#guard Stack.Routes.supplied both 1 2 [false,true,false]
#guard !Stack.Routes.supplied both 1 2 [true,false,false]
#guard !Stack.Routes.supplied both 0 1 [true,true]

-- A real primitive model with a visible counter and a possible exception
-- at any poll. The rescue body can request a retry at the updated PC.
private def number (l : Label) (stack : List Value) : Option (List Value) := do
  match stack with
  | .integer 0 :: .integer n :: tail =>
    if l = send ">" 1 then return .bool (n > 0) :: tail
    if l = send "<" 1 then return .bool (n < 0) :: tail
    none
  | .integer n :: tail =>
    if l = send "positive?" 0 then return .bool (n > 0) :: tail
    if l = send "negative?" 0 then return .bool (n < 0) :: tail
    none
  | _ => none

private def runtime (fault : Nat) (again : Bool) : Services Nat where
  vm.primitive := fun _ l s =>
    match number l s.stack with
    | some vs => .ok {s with stack := vs}
    | none => .error .invalid
  vm.interrupt := fun s =>
    let t := {s with world := s.world+1}
    if t.world == fault then .error (.raised (.ref 10) t) else .ok t
  reason := fun v _ => if v == .ref 11 then .retry else .error
  payload := fun v _ => v
  child := fun _ _ t =>
    if again then .raised (.ref 11) t else .returned (.ref 12) t
  pop := fun v t => .raised v t

private def observe (body : Body) (pc : Nat) (flag : Bool) (i : Int) (fault : Nat) (again : Bool) :
    Option (Bool × Value × Nat × History) :=
  let s : State Nat := ⟨[],#[.integer i,.bool flag],.nil,0⟩
  match atTime pool (runtime fault again) body 50 ⟨.pc pc s,[]⟩ with
  | ⟨.done (.returned v t),events⟩ => some (true,v,t.world,events.reverse)
  | ⟨.done (.raised v t),events⟩ => some (false,v,t.world,events.reverse)
  | _ => none

#guard observe a 0 true 3 0 false == some (true,.bool true,2,[.poll [.bool true],.poll [.bool true]])
#guard observe b 0 false 3 1 false == some (true,.ref 12,2,
  [.poll [.bool false],.handler 3 1 0 (.ref 10) [],.poll [.ref 12]])
#guard observe a 0 false 3 1 true == some (true,.bool false,3,
  [.poll [.bool false],.handler 3 1 0 (.ref 10) [],.handler 7 0 0 (.ref 11) [],
   .poll [.bool false],.poll [.bool false]])
#guard observe b 0 true 3 2 false == some (false,.ref 10,2,
  [.poll [.bool true],.poll [.bool true],.unwind (.ref 10)])

private def casesMatch : Bool := Id.run do
  for (x,y) in (entries a).zip (entries b) do
    for n in [-1,0,1] do
      for condition in [true,false] do
        for fault in [0,1,2,3] do
          for retry in [false,true] do
            let l := observe a x condition n fault retry
            let r := observe b y condition n fault retry
            if l.isNone || l != r then return false
  return true

#guard casesMatch

-- Check the class lookup at PC 1, including the original argument
-- computation. No temporary may consume the class or the raise receiver.
private def classRead := word "opt_getconstant_path" 0
private def makeArgs := #[plain "putself", classRead, load, send "to_s" 0]
private def makeBody : Body := {missing with
  frame := {missing.frame with paths := #[2,atoms.size]}
  code := #[⟨plain "putself",0,none⟩,⟨classRead,1,none⟩,⟨load,3,none⟩,
    ⟨send "to_s" 0,5,none⟩,⟨send "new" 1,8,none⟩,
    ⟨send "raise" 1 20,11,none⟩,⟨plain "leave",14,none⟩]
  size := 15}
private def lookupClass (body : Body) (allow := fun _ : Label => true) :=
  Stack.Exceptions.identify ["exception:n"] pool body allow 8 makeArgs 1

#guard (lookupClass makeBody).any fun loc => loc.pc == 1 && loc.name == "n"
#guard (lookupClass makeBody (fun l => l.opcode != "send")).isNone
#guard (lookupClass {makeBody with frame := {makeBody.frame with optional := optional 3}}).isNone
#guard (lookupClass {makeBody with code := makeBody.code.push ⟨plain "jump",15,some 5⟩}).isNone
#guard (Stack.Exceptions.identify [] pool makeBody (fun _ => true) 8 makeArgs 1).isNone
#guard Stack.Operands.height [send "to_s" 0,load] == some 1
#guard (Stack.Operands.height [load, send "to_s" 0]).isNone
#guard (Stack.Operands.height [plain "swap",load,load]).isNone
#guard (Stack.Operands.height [plain "dup"]).isNone

-- Every claim of every handler is required. A partial analysis cannot
-- certify an entry. Test the actual compositional checker here.
private def checks : Image := (rawImage pool #[makeBody])
private def builds : Plan := [⟨8,8,.law 0 (.exception makeArgs 1) 14 14⟩]
private def analyze (plan : Plan) :=
  Stack.Context.all.analyze ["exception:n"] checks (fun _ => plan) 0
#guard (analyze builds).any (·.length == 1)
#guard (analyze []).isNone
#guard (analyze (builds ++ [⟨2,2,.law 2 (.leading load #[] none) 6 6⟩])).isNone
#guard (analyze ([⟨0,0,.same⟩] ++ builds ++ [⟨15,15,.endPC⟩])).any (·.length == 1)

private def textPool := pool.push blank
private def text := word "putobject" pool.size
private def stringInput := Stack.Strings.inspect textPool text
#guard stringInput #[load] none == some (.slot 0)
#guard stringInput #[load,send "to_s" 0] (some text) == some (.operation (send "to_s" 0))
#guard (stringInput #[load,send "+" 1] none).isNone -- cannot take the previous string
#guard (stringInput #[load,load] none).isNone
#guard (stringInput #[load] (some (word "putobject" 0))).isNone -- not a string
#guard (Stack.Strings.inspect textPool (word "dupstring" pool.size) #[load] none).isNone

-- A duplicated prefix is supported only for a framed computation.
private def copyText := word "dupstring" pool.size
private def protectedText (arg : Array Label) := Stack.Duplicate.inspect textPool copyText arg none
#guard protectedText #[load] == some (.slot 0)
#guard protectedText #[load,copyText,copyText,send "tr" 2] == some (.operation (send "tr" 2))
#guard (protectedText #[load,send "tr" 2]).isNone
#guard (protectedText #[text,send "to_s" 0]).isSome
#guard (protectedText #[load,plain "pop",load]).isNone
#guard (Stack.Duplicate.inspect textPool (word "dupchilledstring" pool.size) #[load] none).isNone
#guard (Stack.Duplicate.inspect textPool (word "dupstring" 0) #[load] none).isNone

-- A copied suffix is consumed immediately. Its load must still name
-- a valid UTF-8 literal. Prefix and suffix obligations are independent.
private def endsWith (arg : Label) :=
  Stack.Duplicate.inspect textPool copyText #[load,send "to_s" 0] (some arg)
#guard endsWith copyText == some (.operation (send "to_s" 0))
#guard endsWith text == some (.operation (send "to_s" 0))
#guard stringInput #[load] (some copyText) == some (.slot 0)
#guard (endsWith (word "dupchilledstring" pool.size)).isNone
#guard (endsWith (word "dupstring" 0)).isNone
#guard (endsWith (word "dupstring" textPool.size)).isNone
#guard (endsWith (plain "dupstring")).isNone
#guard (endsWith {copyText with operands := [.word pool.size,.word pool.size]}).isNone
#guard !(Text.suffixOK (pool.push {blank with bytes := ⟨#[0xff]⟩}) copyText)
#guard !(Text.suffixOK (pool.push {blank with fields := #[0]}) copyText)
#guard (Stack.Duplicate.inspect textPool copyText #[load,send "to_s" 1] (some copyText)).isNone

-- Check the symbol at each dispatch and the identity of all other
-- literals. Numeric slots cannot stand in for a variable or a call.
private def small : IBF.Literal := ⟨245,#[25],.empty⟩
private def large : IBF.Literal := ⟨245,#[85],.empty⟩
private def orderArgs := ["integer-order:n"]
private def comparisons := atoms ++ Exchange.extra orderArgs #[large,small,symbol "n"] ++ #[symbol "n"]
private def less : Exchange.Change := ⟨word "putobject" (atoms.size+2),#[load],.le,false⟩
private def named (l : Label) : Option String := if l = load then some "n" else none
#guard decide (Exchange.integers #[large,symbol "n",small,minusOne] = #[small,large])
#guard Exchange.immediate comparisons less.literal == some 12
#guard Exchange.immediate comparisons (word "putobject" (atoms.size+3)) == some 42
#guard less.valid orderArgs comparisons named
#guard !(less.valid ["integer-order:m"] comparisons named)
#guard !(less.valid orderArgs (comparisons.setIfInBounds atoms.size (symbol ">=")) named)
#guard (Stack.Integers.inspect comparisons less).isSome
#guard (Stack.Integers.inspect comparisons {less with literal := word "putobject" (atoms.size+4)}).isNone
#guard (Stack.Integers.inspect comparisons {less with expression := #[load,load]}).isNone
#guard (Stack.Integers.inspect comparisons {less with expression := #[send "==" 1]}).isNone
#guard !({less with literal := {less.literal with event := 8}}.valid orderArgs comparisons named)
#guard (Stack.Integers.inspect comparisons {less with expression := #[load,plain "pop",flag]}).isNone

-- The exchange and the predicate cover a single interval. A branch,
-- optional entry or handler may not resume at the producer, at either
-- comparison or at an operand, even when the search found a good plan.
namespace Order

private def terms := ["numeric-predicates","integer-order:length"]
private def literals := pool.push (symbol "length")
private def call : Label := ⟨"send",0,[.call (pool.size+1) 16 0 [],.word 0]⟩
private def q : OrderTest := ⟨#[load],call,.positive⟩
private def lhs : Body :=
  ⟨#[],frame 13 15 16,#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 15⟩,
    ⟨zero,4,none⟩,⟨load,5,none⟩,⟨call,7,none⟩,⟨send "<" 1,10,none⟩,
    ⟨plain "jump",13,some 16⟩,⟨plain "putnil",15,none⟩,⟨plain "leave",16,none⟩],17⟩
private def rhs : Body :=
  ⟨#[],frame 12 14 15,#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 14⟩,
    ⟨load,4,none⟩,⟨call,6,none⟩,⟨send "positive?" 0,9,none⟩,
    ⟨plain "jump",12,some 15⟩,⟨plain "putnil",14,none⟩,⟨plain "leave",15,none⟩],16⟩
private def picked :=
  ((Site.pair 4096 terms literals lhs rhs).bind fun c => schedule lhs rhs c.hints).getD []
private def verified (x y : Body) (p := literals) (ts := terms) :=
  Exec.Index.validate 4096 ts p x y picked
private def replace (x : Body) (i : Nat) (op : Op) := {x with code := x.code.setIfInBounds i op}
private def redirect (x : Body) (pc : Nat) := replace x 1 ⟨plain "branchunless",2,some pc⟩
private def altered (x : Body) (i n : Nat) :=
  {x with frame := {x.frame with handlers := x.frame.handlers.setIfInBounds i n}}

#guard q.valid terms literals lhs
#guard !(q.valid ["numeric-predicates","integer-order:size"] literals lhs)
#guard !({q with inputs := #[]}.valid terms literals lhs)
#guard !({q with inputs := #[load,load]}.valid terms literals lhs)
#guard !({q with inputs := #[plain "checked-value"]}.valid terms literals lhs)
#guard !({q with call := {call with operands := [.call (pool.size+1) 16 0 [],.word 1]}}.valid terms literals lhs)
#guard verified lhs rhs
#guard Exec.validate 4096 terms literals lhs rhs picked
#guard !(Exec.validate 128 terms literals lhs rhs picked)
#guard !(Exec.validate Exchange.mode terms literals lhs rhs picked)
#guard !(verified lhs rhs literals ["numeric-predicates"])
#guard !(verified lhs rhs literals ["integer-order:length"])
#guard link picked 4 4 && link picked 13 12 && !link picked 7 6 && !link picked 10 9
#guard !(verified (replace lhs 2 ⟨plain "putobject_INT2FIX_1_",4,none⟩) rhs)
#guard !(verified (replace lhs 5 ⟨send ">" 1,10,none⟩) rhs)
#guard !(verified lhs (replace rhs 3 ⟨{call with event := 1},6,none⟩))
#guard !(verified lhs (replace rhs 4 ⟨send "negative?" 0,9,none⟩))
#guard !(verified lhs rhs (literals.setIfInBounds pool.size (symbol "size")))
#guard !(verified lhs rhs (literals.setIfInBounds (atomId (symbol ">")) (symbol ">=")))
#guard !(verified lhs rhs (literals.setIfInBounds (atomId (symbol "positive?")) (symbol "negative?")))
#guard !(verified (redirect lhs 7) (redirect rhs 6))
#guard !(verified (redirect lhs 10) (redirect rhs 9))
#guard !(verified lhs (redirect rhs 7))
#guard !(verified {lhs with frame := {lhs.frame with optional := optional 7}}
  {rhs with frame := {rhs.frame with optional := optional 6}})
#guard !(verified (altered lhs 3 10) (altered rhs 3 9))
#guard !(verified (altered lhs 4 7) (altered rhs 4 6))

end Order

-- Require the same declared source path and operand on both sides.
namespace FileOperand

private def grants := ["numeric-predicates", "file-number:lib/a.rb:n"]
private def paths := pool ++ #[⟨69,#[1,1],"lib/a.rb".toUTF8⟩,⟨69,#[1,1],"test/a.rb".toUTF8⟩]
private def located (body : Body) (i := pool.size) :=
  {body with frame := {body.frame with metadata := body.frame.metadata.setIfInBounds 7 i}}
private def old := located a
private def new := located b
private def other := pool.size+1
private def renamed (body : Body) :=
  {body with frame := {body.frame with locals := #[atoms.size+1,atoms.size+1]}}
private def checks (x y : Body) (values := grants) (p := paths) :=
  Exec.Index.validate 128 values p x y plan

#guard checks old new
#guard Exec.validate 128 grants paths old new plan
#guard FileNumber.permit grants paths old load == some "file-number:lib/a.rb:n"
#guard FileNumber.permit grants paths new load == some "file-number:lib/a.rb:n"
private def fileOnly := ["file-number:lib/a.rb:n"]
#guard checks old new fileOnly
#guard Exec.validate 4096 fileOnly paths old new plan
#guard !(checks (located a other) new fileOnly)
#guard !(checks old (located b other) fileOnly)
#guard !(checks (renamed old) new fileOnly)
#guard !(checks old (renamed new) fileOnly)
#guard !(checks old new ["number:n"])
#guard !(checks old new ["number:n","file-number:test/a.rb:n"])
#guard !(checks old new ["file-number:lib/a.rb:condition"])
#guard !(checks old new [])
#guard !Site.numeric fileOnly paths old (plain "putobject_INT2FIX_1_")
#guard Site.numeric grants paths old (plain "putobject_INT2FIX_1_")
#guard !(checks old new ["numeric-predicates"])
#guard !(checks old new ["numeric-predicates", "file-number:lib/a.rb:condition"])
#guard !(checks old new ["numeric-predicates", "file-number:a.rb:n"])
#guard !(checks old new ["numeric-predicates", "file-number:lib/A.rb:n"])
#guard !(checks (located a other) new)
#guard !(checks old (located b other))
#guard !(checks (located a other) (located b other))
#guard !(checks (renamed old) new)
#guard !(checks old (renamed new))
#guard !(checks old new grants (paths.setIfInBounds pool.size ⟨69,#[1,0],"lib/a.rb".toUTF8⟩))
#guard !(checks old new grants (paths.setIfInBounds pool.size (symbol "lib/a.rb")))
#guard !(checks old new grants (paths.setIfInBounds pool.size ⟨69,#[1,1],"lib/a.rb ".toUTF8⟩))
#guard !(checks old new grants (paths.setIfInBounds pool.size ⟨69,#[1,1],⟨#[255]⟩⟩))
#guard !(checks (located a paths.size) (located b paths.size))
#guard checks (located a other) (located b other) args
#guard checks (located a other) (located b other) ["numeric-predicates", "file-number:test/a.rb:n"]
-- No ambiguous colon splitting, even in a direct non-CLI query.
#guard !(checks old new ["numeric-predicates", "file-number:lib/a.rb:m:n"]
  (paths.setIfInBounds atoms.size (symbol "m:n")))

end FileOperand

-- Integer order only covers a read in the very comparison with the
-- literal on the left. Reuse both branches and all entries from a/b.
namespace LocalOrder

private def terms := ["numeric-predicates","integer-order:n"]
private def lhs : Body := {a with code := #[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 12⟩,
    ⟨zero,4,none⟩,⟨load,5,none⟩,⟨send "<" 1,7,none⟩,⟨plain "jump",10,some 18⟩,
    ⟨zero,12,none⟩,⟨load,13,none⟩,⟨send ">" 1,15,none⟩,⟨plain "leave",18,none⟩]}
private def picked :=
  ((Site.pair 128 terms pool lhs b).bind fun c => schedule lhs b c.hints).getD []
private def verified (x y : Body) (p := pool) (ts := terms) :=
  Exec.Index.validate 128 ts p x y picked

#guard verified lhs b
#guard Exec.validate 128 terms pool lhs b picked
#guard verified lhs b pool args
#guard link picked 4 4 && !link picked 5 4 && !link picked 7 6 && link picked 12 11
#guard !(verified lhs b pool ["numeric-predicates"])
#guard !(verified lhs b pool ["integer-order:n"])
#guard !(verified lhs b pool ["numeric-predicates","integer-order:condition"])
#guard !(Exec.validate 128 terms pool a b plan)
#guard !(verified lhs b (pool.setIfInBounds atoms.size (symbol "m")))
#guard !(verified lhs b (pool.setIfInBounds (atomId (symbol ">")) (symbol ">=")))
#guard !(verified lhs b (pool.setIfInBounds (atomId (symbol "<")) (symbol ">")))
#guard !(verified lhs b (pool.setIfInBounds (atomId (symbol "negative?")) (symbol "positive?")))
#guard !(verified (Order.replace lhs 2 ⟨plain "putobject_INT2FIX_1_",4,none⟩) b)
#guard !(verified (Order.replace lhs 3 ⟨flag,5,none⟩) b)
#guard !(verified (Order.replace lhs 3 ⟨{load with event := 1},5,none⟩) b)
#guard !(verified lhs (set 6 ⟨flag,11,none⟩))
#guard !(verified lhs (set 7 ⟨send "positive?" 0,13,none⟩))
#guard !(verified (Order.redirect lhs 5) (Order.redirect b 4))
#guard !(verified (Order.redirect lhs 7) (Order.redirect b 6))
#guard !(verified {lhs with frame := {lhs.frame with optional := optional 13}}
  {b with frame := {b.frame with optional := optional 11}})
#guard !(verified (Order.altered lhs 3 5) (change 3 4))
#guard !(verified (Order.altered lhs 4 7) (change 4 6))

end LocalOrder

-- A link must include the exact intermediate prefix and suffix.
-- Joining two locally valid rewrites at an unrelated body is invalid.
private def outer : Exchange.Change :=
  {less with literal := zero, expression := #[plain "putself"] ++ less.emit false ++ #[send "[]" 1]}
private def nested : Substitution Exchange.Change :=
  ⟨#[plain "putself"],less,#[send "[]" 1,zero,outer.test.flip.call]⟩
private def exchangeTrace : Exchange.Group :=
  ⟨outer.emit false,nested.code Exchange.Change.emit true,[⟨#[],outer,#[]⟩,nested]⟩
private def exchangeOK (xs : Exchange.Group) :=
  Exchange.valid xs ["integer-order:n","integer-order:[]"] comparisons
    (fun l => if l = load then some "n" else if l = send "[]" 1 then some "[]" else none)

#guard exchangeOK exchangeTrace
#guard !(exchangeOK {exchangeTrace with changes := exchangeTrace.changes.reverse})
#guard !(exchangeOK {exchangeTrace with changes := [⟨#[],outer,#[]⟩]})
#guard !(exchangeOK {exchangeTrace with changes := [⟨#[],outer,#[]⟩,{nested with front := #[load]}]})
#guard !(exchangeOK {exchangeTrace with changes := [⟨#[],outer,#[]⟩,{nested with rest := #[]}]})
#guard !(exchangeOK {exchangeTrace with after := exchangeTrace.after.push load})
#guard (Exchange.suggest comparisons exchangeTrace.before exchangeTrace.after 0 false).any exchangeOK
#guard (Exchange.suggest comparisons exchangeTrace.after exchangeTrace.before 0 true).any exchangeOK

-- A saved empty string must originate in a real pool slot. Only an
-- independent stack expression and a separate unwritten local qualify.
private def tailText (arg : Array Label) := Stack.Trailing.check textPool arg text
#guard tailText #[load] == some (.slot 0)
#guard (tailText #[load,send "+" 1]).isNone
#guard (tailText #[load,plain "dup"]).isNone
#guard (Stack.Trailing.check #[] #[load] text).isNone
#guard (Stack.Trailing.check textPool #[load] copyText).isSome
#guard (Stack.Trailing.check textPool #[load] (word "dupchilledstring" pool.size)).isNone
#guard Stack.Trailing.last #[load] (some flag) == some (some 1)
#guard (Stack.Trailing.last #[load] (some (send "to_s" 0))).isNone
#guard (Stack.Trailing.last #[word "setlocal_WC_0" 4] (some flag)).isNone

-- A break table can mention a block without entering it as a handler.
private def owner (kind : Nat) : Body :=
  {missing with frame := {missing.frame with handlers := #[2,kind,0,2,3,0]}}
private def hasChild (kind : Nat) : Image := (rawImage pool #[owner kind,makeBody])
#guard (Stack.Origin.rows (owner 9)).length == 1
#guard Stack.Local.directOnly (hasChild 9) 1
#guard Stack.Scope.scope (hasChild 9) 0 == [0]
#guard !Stack.Local.directOnly (hasChild 3) 1
#guard !Stack.Local.directOnly (hasChild 5) 1
#guard (Stack.Scope.scope (hasChild 3) 0).contains 1
#guard (Stack.Scope.scope (hasChild 5) 0).contains 1
#guard !Stack.Scope.containsHandlers (hasChild 3) [0]

private def ownedClaims (kind : Nat) (args : List String) (w : Plan := builds) :=
  Stack.Context.all.inventory args (hasChild kind) (fun i => if i = 1 then w else [])
-- The owner has no changes. A handler is covered at both entries.
#guard (ownedClaims 3 ["exception:n"]).map (·.map List.length) == some [1,1]
#guard (ownedClaims 5 ["exception:n"]).map (·.map List.length) == some [1,1]
#guard (ownedClaims 9 ["exception:n"]).map (·.map List.length) == some [0,1]
#guard (ownedClaims 3 []).isNone
#guard (ownedClaims 9 []).isNone
#guard (ownedClaims 5 ["exception:n"] (builds ++ [⟨0,0,.law 0 (.leading load #[] none) 6 6⟩])).isNone

-- The exact predicate result is required when it can escape. When
-- discarded, no difference in the operand survives to continuation.
private def sameWhere (xs ys : List Predicate.Unary) (view : Predicate.Consumer) :=
  (Predicate.Change.mk xs ys view .any).valid
#guard sameWhere [.eqNil] [.nilTest] .value
#guard sameWhere [.caseNil] [.nilTest] .value
#guard sameWhere [.neNil] [.nilTest,.negate] .value
#guard sameWhere [.negate,.negate,.negate] [.negate] .value
#guard !sameWhere [.negate] [.negate] .value
#guard !sameWhere [.negate,.negate] [.nilTest,.negate] .value
#guard sameWhere [.negate,.negate] [.nilTest,.negate] .discard
#guard sameWhere [.negate] [] .discard
#guard !sameWhere [.negate] [] (.test .ifFalse .ifTrue)
#guard !sameWhere [.negate,.negate] [] (.test .ifFalse .ifFalse) -- false vs nil at poll
#guard !sameWhere [.negate,.negate] [] (.test .ifTrue .ifTrue) -- true vs 0 at poll
#guard sameWhere [.nilTest,.negate] [.negate,.negate] (.test .ifNil .ifNil)
#guard sameWhere [.neNil] [.nilTest,.negate] (.test .ifFalse .ifFalse)
#guard !sameWhere [.neNil] [.nilTest,.negate] (.test .ifTrue .ifFalse)

private def givenWhere (claim : Contracts.Return) (xs ys : List Predicate.Unary) (view : Predicate.Consumer) :=
  (Predicate.Change.mk xs ys view (.returned (send "size" 0) "size" claim)).valid

#guard givenWhere .nonFalse [.negate,.negate] [.nilTest,.negate] .value
#guard !givenWhere .nonNil [.negate,.negate] [.nilTest,.negate] .value
#guard givenWhere .truthy [.negate,.negate] [.nilTest,.negate] .value
#guard givenWhere .nonNil [.negate,.negate] [] (.test .ifFalse .ifFalse)
#guard !givenWhere .nonFalse [.negate,.negate] [] (.test .ifFalse .ifFalse)
#guard !givenWhere .truthy [.negate,.negate] [] (.test .ifTrue .ifTrue)
#guard !(Predicate.Change.mk [.negate,.negate] [] .value (.literal (plain "putnil") .nil)).valid

#guard Stack.Standard.only 4096 ["nil-comparison","boolean-negation"]
#guard Stack.Standard.only 65536 ["nil-comparison"]
#guard Stack.Standard.only 32768 ["boolean-negation"]
#guard !Stack.Standard.only 4096 ["boolean-negation","non-nil:work"]
#guard !Stack.Standard.only 4096 ["boolean-negation","string-conversion"]
#guard !Stack.Standard.only 4096 ["boolean-negation","numeric-predicates"]
#guard !Stack.Standard.only 128 ["nil-comparison"]

open Stack.Context

private def formalInputs : List (Claim NumberInput) :=
  [⟨0,10,.mk (.slot 1 (.argument 0)) false .positive⟩,
   ⟨0,20,.mk (.slot 1 (.argument 0)) false .positive⟩]
private def optionalInputs : List (Claim Stack.Aliases.Demand) :=
  [⟨0,1,.keys ⟨0,.slot 0 (.mixed ⟨none,true,[]⟩),[zero]⟩⟩]
private def varargs : Body :=
  {formal with frame := {formal.frame with
    metadata := #[1,4101,2,1,0,0,0]
    locals := Array.replicate 8 0}}
#guard Dependencies.numbers.inputs formalInputs == [1]
#guard Dependencies.numbers.required formal formalInputs == some [0]
#guard Dependencies.aliases.inputs optionalInputs == [0]
#guard Dependencies.aliases.required formal optionalInputs == some []
#guard Dependencies.aliases.fixed formal optionalInputs == [0]
#guard Dependencies.aliases.required varargs optionalInputs == some []
#guard Dependencies.aliases.required (withChild 0) optionalInputs == some [1]
#guard Stack.Local.initialized (signature varargs) 2
#guard !Stack.Local.initialized (signature varargs) 6
#guard !Stack.Local.initialized (signature varargs) 7
#guard !Stack.Local.initialized (signature varargs) 8
#guard (Dependencies.aliases.required {formal with frame := {formal.frame with
    metadata := #[1,3,2,1,1,0,0]}} optionalInputs) == some [1]

namespace OptionalEntry
open Stack Stack.Compatibility

private def probe : Body :=
  {formal with
    frame := {formal.frame with metadata := #[1,2,1,0,1,0,0], optional := optional 3, locals := #[atoms.size]}
    code := #[⟨zero,0,none⟩,⟨word "setlocal_WC_0" 3,1,none⟩,⟨load,3,none⟩,⟨plain "leave",5,none⟩]
    size := 6}
private def inspect (q : Body) := Binding.inspect (rawImage pool #[q]) 0 0 0 3 true
private def startAt (xs : List Value) := bindPositional (signature probe) xs
private def known (q : Body) :=
  (inspect q).any (Compatibility.binding Compatibility.number)

-- A missing argument and an explicit nil have equal local tables
-- but select different PCs. Never infer the entry from slot contents.
#guard startAt [] == some (0,#[.nil])
#guard startAt [.nil] == some (1,#[.nil])
#guard startAt [.integer 6] == some (1,#[.integer 6])
#guard (startAt [.integer 6,.nil]).isNone
#guard entries probe == [0,3]
#guard Dependencies.inputAt probe [] 0 == some .nil
#guard Dependencies.inputAt probe [.nil] 0 == some .nil
#guard Dependencies.inputAt probe [.integer 6] 0 == some (.integer 6)
#guard Dependencies.inputAt probe [.integer 6] 1 == none
#guard inspect probe == some (.joined 0 [3] false [(0,.constant (.integer 0))])
#guard known probe
#guard !known {probe with code := probe.code.setIfInBounds 0 ⟨plain "putnil",0,none⟩}
#guard (inspect {probe with frame := {probe.frame with optional := optional 1}}).isNone
#guard (inspect {probe with code := probe.code.push ⟨plain "jump",6,some 1⟩}).isNone
#guard !Compatibility.binding Compatibility.number (.stored false [(2,.constant (.bool false))] [])
#guard Compatibility.binding Compatibility.number (.stored true [(2,.constant (.bool false))] [])
#guard !Compatibility.binding Compatibility.number (.joined 0 [3] true [(2,.constant (.bool true))])
#guard !Compatibility.binding integral (.joined 0 [3] false [(2,.constant (.ref 7))])
#guard Compatibility.binding Compatibility.number (.joined 0 [3] false [(2,.constant (.ref 7))])
end OptionalEntry

namespace Qualified
open Stack Identity

private def table := atoms ++ #[symbol "Box", symbol "enabled", symbol "x",⟨242,#[20],.empty⟩]
private def slot := atoms.size
private def dispatch (n f block : Nat) (ks : List Nat) : Label :=
  ⟨"send",0,[.call 1 f n ks,.word block]⟩
private def keys := [slot+1,slot+2]
private def callOp := dispatch 2 32 0 keys
private def site : Signature := ⟨some "Box","new",0,["enabled","x"],false,[(1,.yes)]⟩
private def clause := "returns:Box.new/0/kw/enabled=true/x:Array"
private def info : Identity.Source := ⟨"Array",.dispatch site⟩
private def edit : Identity.Change := ⟨callOp,info,[],[.test .ifNil]⟩

#guard edit.permitted Identity.mode [clause] table
#guard !edit.permitted Identity.mode ["returns:::Box.new/0/kw/enabled=true/x:Array"] table
#guard site.base.specialize "Box.new/0/kw/enabled=true/x" == some site
#guard site.name == "Box.new/0/kw/enabled=true/x"
#guard !{site with fixed := [(2,.yes)]}.valid
#guard !{site with fixed := [(1,.yes),(1,.no)]}.valid
#guard !(Signature.read table (some "Box") (dispatch 1 32 0 keys)).isSome
#guard !(Signature.read table (some "Box") (dispatch 2 32 0 [slot+1,slot+1])).isSome
#guard [dispatch 2 32 0 keys.reverse, dispatch 3 32 0 keys,
  dispatch 2 32 1 keys, dispatch 2 36 0 keys, dispatch 2 33 0 keys].all
    fun l => !info.valid [clause] table l
#guard !Identity.consistent [clause,"returns:new/0/kw/enabled/x:Hash"]
#guard Identity.consistent [clause,"returns:new/0/kw/enabled=false/x:Hash"]
#guard Identity.consistent [clause,"returns:::Box.new/0/kw/enabled=true/x:Hash"]

-- These bodies all use the exact same final send and the same hint.
-- Only the producing instructions, predecessors or constant table vary.
private def fixture : Body :=
  ⟨#[],{formal.frame with optional := .empty, paths := #[2,slot]},#[
    ⟨word "opt_getconstant_path" 0,0,none⟩,⟨word "putobject" (slot+3),2,none⟩,
    ⟨flag,4,none⟩,⟨plain "branchunless",6,some 11⟩,⟨zero,8,none⟩,
    ⟨plain "jump",9,some 12⟩,⟨plain "putnil",11,none⟩,
    ⟨callOp,12,none⟩,⟨plain "leave",15,none⟩],16⟩

private def evidence (b : Body) := Delivery.inspect (rawImage table #[b]) 0 0 12 edit
private def change (i : Nat) (op : Op) := {fixture with code := fixture.code.setIfInBounds i op}

#guard (evidence fixture).any fun r => r.proof.length == 2 && r.proof.all fun e =>
  e.requests.contains (.operands 8) && e.requests.contains (.poll 9 e.target.depth)
#guard (evidence (change 1 ⟨word "putobject" (atomId nilValue),2,none⟩)).isNone
#guard (evidence (change 1 ⟨load,2,none⟩)).isNone
#guard (evidence (change 1 ⟨plain "putnil",2,none⟩)).isNone
#guard (evidence (change 3 ⟨plain "branchunless",6,some 12⟩)).isNone
#guard (evidence (change 4 ⟨plain "swap",8,none⟩)).isNone
#guard (evidence {fixture with frame := {fixture.frame with optional := optional 12}}).isNone
#guard (evidence {fixture with frame := {fixture.frame with paths := #[3,slot]}}).isNone
#guard (evidence {fixture with frame := {fixture.frame with paths := #[2,slot+1]}}).isNone
end Qualified

namespace MergedInput
open Stack Stack.Lineage

private def write := word "setlocal_WC_0" 3
private def one := plain "putobject_INT2FIX_1_"
private def joined (first last : Label) : Body :=
  ⟨#[],{formal.frame with optional := .empty},#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 7⟩,
    ⟨first,4,none⟩,⟨plain "jump",5,some 8⟩,
    ⟨last,7,none⟩,⟨write,8,none⟩,⟨load,10,none⟩,⟨plain "leave",12,none⟩],13⟩

private def seed : Lineage.Node := ⟨10,.slot 0,{}⟩
private def body := joined zero one
private def proof := propose body seed
private def read (rhs : Body) (nodes : List Lineage.Node) :=
  Lineage.validate (rawImage pool #[rhs]) 0 0 seed nodes
private def good (rhs : Body) :=
  (read rhs proof).any (fun data => Compatibility.binding Compatibility.number (.flow data))
private def shorter (pc : Nat) := proof.filter (·.pc != pc)
private def replace (j : Nat) (change : Op) := {body with code := body.code.setIfInBounds j change}
#guard good body
#guard !good (joined zero (plain "putnil"))
#guard !good (joined (plain "putnil") one)
#guard (read body proof).any (fun data => data.contains (.poll 5 0) &&
  data.contains (.output 4 {} (.constant (.integer 0))) &&
  data.contains (.output 7 {} (.constant (.integer 1))))
#guard [5,8,10].all fun pc => (read body (shorter pc)).isNone
#guard (read (replace 1 ⟨plain "branchunless",2,some 8⟩) proof).isNone
#guard (read {body with frame := {body.frame with optional := optional 8}} proof).isNone
#guard (read {body with frame := {body.frame with handlers := #[0,7,0,7,8,0]}} proof).isNone
#guard (read (replace 4 ⟨plain "dup",7,none⟩) proof).isNone
#guard (read (replace 3 ⟨plain "branchif",5,some 8⟩) proof).isNone

-- Pull a retained copy through dup and a branch. Never trust a
-- claimed filter after changing the branch or adding a bypass.
private def choose (branch : String) (copy : Label := plain "dup") : Body :=
  {body with code := #[⟨plain "putnil",0,none⟩,⟨copy,1,none⟩,
    ⟨plain branch,2,some 6⟩,⟨plain "pop",4,none⟩,⟨one,5,none⟩,
    ⟨write,6,none⟩,⟨load,8,none⟩,⟨plain "leave",10,none⟩], size := 11}
private def selected : Lineage.Node := ⟨8,.slot 0,{}⟩
private def viaOr := propose (choose "branchif") selected
private def branch (q : Body) (nodes : List Lineage.Node) :=
  Lineage.validate (rawImage pool #[q]) 0 0 selected nodes
private def accepts (name : String) :=
  let q := choose name
  (branch q (propose q selected)).any (fun data =>
    Compatibility.binding Compatibility.number (.flow data))

#guard accepts "branchif" && !accepts "branchunless" && !accepts "branchnil"
#guard (branch (choose "branchif") viaOr).any (fun data =>
  data.contains (.output 0 ⟨false,false,true⟩ (.constant .nil)))
#guard (branch (choose "branchunless") viaOr).isNone
#guard (branch (choose "branchnil") viaOr).isNone
#guard (branch (choose "branchif" one) viaOr).isNone
#guard (branch (choose "branchif") (viaOr.filter (·.pc != 1))).isNone
#guard (branch (choose "branchif") (viaOr.map fun v => {v with allowed := {}})).isNone
#guard (branch (choose "branchif") (viaOr.map fun v =>
  if v.pc == 2 then {v with cell := .stack 0} else v)).isNone

end MergedInput

-- Change the hidden jump, the class or the argument height while
-- reusing a valid certificate. The label of the send alone cannot suffice.
private def spellings := ["method-alias:Integer:days:day"]
private def aliasPool := atoms ++ Methods.extra spellings
private def duration : Methods.Call :=
  ⟨.integer,atoms.size,atoms.size+1,0,plain "putobject_INT2FIX_1_",true,0,[]⟩

private def guardedCall (side : Bool) (exit : Nat := 7) : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty, handlers := #[], locals := #[]},#[
    ⟨duration.load,0,none⟩,⟨plain "dup",1,none⟩,⟨plain "branchnil",2,some exit⟩,
    ⟨duration.send side,4,none⟩,⟨plain "leave",7,none⟩],8⟩

private def calls : Plan :=
  [⟨0,0,.law 0 (.aliasRead (.method duration) false) 7 7⟩,⟨7,7,.same⟩,⟨8,8,.endPC⟩]

#guard duration.valid spellings aliasPool
#guard !({duration with kind := .float}).valid spellings aliasPool
#guard !({duration with second := duration.first}).valid spellings aliasPool
#guard !({duration with argc := 1}).valid spellings aliasPool
#guard !({duration with arguments := [plain "dup"], argc := 2}).valid spellings aliasPool
#guard !({duration with arguments := [send "to_s" 0], argc := 1}).valid spellings aliasPool
#guard ({duration with arguments := [load,send "to_s" 0], argc := 1}).valid spellings aliasPool
#guard Exec.validate 131072 spellings aliasPool (guardedCall false) (guardedCall true) calls
#guard Exec.validate 4096 spellings aliasPool (guardedCall false) (guardedCall true) calls
#guard !Exec.validate 4096 [] aliasPool (guardedCall false) (guardedCall true) calls
#guard !Exec.validate 131072 spellings aliasPool (guardedCall false) (guardedCall true 4) calls
#guard !Exec.validate 131072 spellings aliasPool (guardedCall false 4) (guardedCall true 4) calls
#guard !Exec.validate 131072 spellings aliasPool (guardedCall false) (guardedCall true 8) calls

-- Only the exact second read and the linked short-circuit target
-- may disappear. Validate adversarial plans independently of search.
private def twice (via : Label := load) (exit : Nat := 11) : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[]},#[
    ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchunless",3,some exit⟩,
    ⟨plain "pop",5,none⟩,⟨via,6,none⟩,⟨send "to_s" 0,8,none⟩,⟨plain "leave",11,none⟩],12⟩

private def once (exit : Nat := 8) : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[]},#[
    ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchnil",3,some exit⟩,
    ⟨send "to_s" 0,5,none⟩,⟨plain "leave",8,none⟩],9⟩

#guard Guard.allowed Fallthrough.mode 32 && !Guard.allowed Fallthrough.mode 16
#guard Guard.allowed Guard.conversionMode 16 && !Guard.allowed Guard.conversionMode 32
#guard !Guard.allowed 131072 16 && !Guard.allowed 131072 32

private def repeatPlan : Plan :=
  [⟨0,0,.read ⟨.local 0 0,[],[],false,false,[],false,[]⟩ 3 3 8 5⟩,⟨8,5,.same⟩,⟨11,8,.same⟩,⟨12,9,.endPC⟩]

private def readLaw := ["non-false:local:n"]
#guard Exec.validate Reads.mode readLaw pool (twice) (once) repeatPlan
#guard Exec.validate 4096 ["truthy:local:n"] pool (twice) (once) repeatPlan
#guard !Exec.validate 4096 ["non-false:n"] pool (twice) (once) repeatPlan
#guard !Exec.validate Reads.mode ["non-false:local:condition"] pool (twice) (once) repeatPlan
#guard !Exec.validate Reads.mode readLaw pool (twice flag) (once) repeatPlan
#guard !Exec.validate Reads.mode readLaw pool (twice load 8) (once) repeatPlan
#guard !Exec.validate Reads.mode readLaw pool (twice) (once 5) repeatPlan
#guard !Exec.validate Reads.mode readLaw pool (twice load 6) (once) repeatPlan
#guard !Stack.Standard.only 4096 readLaw

-- Two nullable tests share a continuation. Reaching the final poll
-- cannot justify changing the *first* poll or reloading a different slot.
private def multiple (jump : Nat := 23) (middle : Label := load) : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[]},#[
    ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchunless",3,some jump⟩,
    ⟨plain "pop",5,none⟩,⟨middle,6,none⟩,⟨send "to_s" 0,8,none⟩,
    ⟨plain "dup",11,none⟩,⟨plain "branchunless",12,some 23⟩,⟨plain "pop",14,none⟩,
    ⟨load,15,none⟩,⟨send "to_s" 0,17,none⟩,⟨send "to_s" 0,20,none⟩,⟨plain "leave",23,none⟩],24⟩

private def successive (jump : Nat := 14) : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[]},#[
    ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchnil",3,some jump⟩,⟨send "to_s" 0,5,none⟩,
    ⟨plain "dup",8,none⟩,⟨plain "branchnil",9,some 14⟩,⟨send "to_s" 0,11,none⟩,
    ⟨plain "leave",14,none⟩],15⟩

private def several (g : Reads.Gate := ⟨[],true,.nonFalse⟩) : Plan :=
  [⟨0,0,.read ⟨.local 0 0,[send "to_s" 0],[],false,false,[],false,[g]⟩ 12 9 20 11⟩,
    ⟨20,11,.same⟩,⟨23,14,.same⟩,⟨24,15,.endPC⟩]

private def chainLaws := ["pure:to_s","non-false:to_s","non-false:local:n"]
#guard Exec.validate Reads.mode chainLaws pool (multiple) (successive) (several)
#guard !Exec.validate Reads.mode chainLaws pool (multiple 20) (successive) (several)
#guard !Exec.validate Reads.mode chainLaws pool (multiple) (successive 11) (several)
#guard !Exec.validate Reads.mode chainLaws pool (multiple 23 flag) (successive) (several)
#guard !Exec.validate Reads.mode chainLaws pool (multiple) (successive) (several ⟨[],true,.truthy⟩)
#guard !Exec.validate Reads.mode ("non-nil:local:n" :: chainLaws) pool (multiple) (successive)
  (several ⟨[],true,.nonNil⟩)
#guard !Exec.validate Reads.mode (chainLaws.erase "non-false:local:n") pool (multiple) (successive) (several)
#guard !Exec.validate Reads.mode (chainLaws.erase "non-false:to_s") pool (multiple) (successive) (several)

-- Branchunless consumes its input, so the original false arm would
-- poll with one fewer value. Only a truthy premise can delete that arm.
private def statement : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[]},#[
    ⟨load,0,none⟩,⟨plain "branchunless",2,some 10⟩,⟨load,4,none⟩,
    ⟨send "to_s" 0,6,none⟩,⟨plain "leave",9,none⟩,⟨plain "putnil",10,none⟩,
    ⟨plain "leave",11,none⟩],12⟩

private def statementPlan : Plan :=
  [⟨0,0,.read ⟨.local 0 0,[],[],true,false,[],false,[]⟩ 2 3 6 5⟩,⟨6,5,.same⟩,
   ⟨9,8,.terminal 0⟩,⟨12,9,.endPC⟩]

-- A consumed test may return true for false. Check its actual
-- operators, their pool slots and the particular result condition.
private def testedRead (op : Label := send "!" 0) : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[]},#[
    ⟨load,0,none⟩,⟨send "nil?" 0,2,none⟩,⟨op,5,none⟩,
    ⟨plain "branchunless",8,some 16⟩,⟨load,10,none⟩,⟨send "to_s" 0,12,none⟩,
    ⟨plain "leave",15,none⟩,⟨plain "putnil",16,none⟩,⟨plain "leave",17,none⟩],18⟩

private def readsIf : Reads.Change :=
  ⟨.local 0 0,[],[],true,false,[.nilTest,.negate],true,[]⟩
private def filteredPlan (change : Reads.Change := readsIf) : Plan :=
  [⟨0,0,.read change 8 3 12 5⟩,⟨12,5,.same⟩,⟨15,8,.terminal 0⟩,⟨18,9,.endPC⟩]

private def tests := ["boolean-negation","nil-comparison"]
private def nonNilRead := "non-nil:local:n" :: tests
#guard Stack.Getters.available tests pool .nilTest
#guard Stack.Getters.available tests pool .negate
#guard !Stack.Getters.available ["boolean-negation"] pool .nilTest
#guard !Stack.Getters.available ("pure:nil?" :: tests) pool .nilTest
#guard !Stack.Getters.available ("unobserved-repeat:nil?" :: tests) pool .nilTest
#guard !Stack.Getters.available ("non-false:nil?" :: tests) pool .nilTest
#guard !Stack.Getters.available tests (pool.set! (atomId (symbol "!")) (symbol "nil?")) .negate
#guard readsIf.legal
#guard !({readsIf with filters := [.negate,.negate]} : Reads.Change).legal
#guard !({readsIf with filters := [.nilTest]} : Reads.Change).legal
#guard !({readsIf with consumed := false} : Reads.Change).legal
#guard !({readsIf with filters := []} : Reads.Change).legal
#guard Exec.validate 4096 nonNilRead pool (testedRead) (once) (filteredPlan)
#guard !Exec.validate 4096 nonNilRead pool (testedRead (send "nil?" 0)) (once) (filteredPlan)
#guard !Exec.validate 4096 nonNilRead pool (testedRead) (once) (filteredPlan {readsIf with filters := []})
#guard !Exec.validate Reads.mode nonNilRead pool (testedRead) (once) (filteredPlan)
#guard !Exec.validate 4096 (nonNilRead.erase "boolean-negation") pool (testedRead) (once) (filteredPlan)
#guard !Exec.validate 4096 (nonNilRead.erase "nil-comparison") pool (testedRead) (once) (filteredPlan)
#guard !Exec.validate 4096 (readLaw ++ tests) pool (testedRead) (once) (filteredPlan)
#guard !Exec.validate 4096 nonNilRead (pool.set! (atomId (symbol "!")) (symbol "nil?"))
  (testedRead) (once) (filteredPlan)

private def trueRead := ["truthy:local:n"]
-- Separate nil targets are sound only when both edges are dead.
private def separatePlan : Plan :=
  ⟨0,0,.read ⟨.local 0 0,[],[],false,true,[],false,[]⟩ 3 3 8 5⟩ :: repeatPlan.tail
#guard Exec.validate Reads.mode trueRead pool (twice) (once 5) separatePlan
#guard !Exec.validate Reads.mode trueRead pool (twice) (once 5) repeatPlan
#guard !Exec.validate Reads.mode readLaw pool (twice) (once 5) separatePlan
#guard !Exec.validate Reads.mode trueRead pool (twice flag) (once 5) separatePlan

#guard Exec.validate Reads.mode trueRead pool statement (once) statementPlan
#guard !Exec.validate Reads.mode readLaw pool statement (once) statementPlan
#guard !Exec.validate Reads.mode trueRead pool
  {statement with code := statement.code.setIfInBounds 4 ⟨plain "nop",9,none⟩} (once) statementPlan
#guard !Exec.validate Reads.mode trueRead pool
  {statement with code := statement.code.setIfInBounds 4 ⟨plain "leave" 16,9,none⟩} (once) statementPlan
#guard !Exec.validate Reads.mode trueRead pool
  {statement with frame := {statement.frame with optional := optional 10}}
  {(once) with frame := {(once).frame with optional := optional 8}} statementPlan
#guard (ReturnArm.Edit.left ⟨4,0⟩ statement).isNone
#guard (ReturnArm.Edit.left ⟨4,0⟩ {statement with
  code := statement.code.setIfInBounds 1 ⟨plain "branchunless",2,some 9⟩}).isSome

private def cacheA : Label := ⟨"getinstancevariable",1,[.word 0,.word 0]⟩
private def cacheB : Label := ⟨"getinstancevariable",0,[.word 0,.word 1]⟩
private def ivars := #[symbol "@field"]
private def oldField : Body := { (twice) with
  frame := {(twice).frame with metadata := (twice).frame.metadata.setIfInBounds 16 2}
  code := #[⟨cacheA,0,none⟩,⟨cacheB,3,none⟩] }
#guard Reads.externalName ivars oldField cacheA cacheB == some "@field"
#guard (Reads.externalName ivars oldField cacheB cacheA).isNone
#guard (Reads.externalName ivars oldField cacheA cacheA).isNone
#guard (Reads.externalName ivars {oldField with
  code := oldField.code.push ⟨⟨"definedivar",0,[.word 0,.word 1,.word 0]⟩,6,none⟩} cacheA cacheB).isNone

-- Changing an earlier index must not drop, reorder, or retarget a
-- later write or a defined? probe. Non-dense tables stay untouched.
private def cacheUsers : Body := {oldField with
  frame := {oldField.frame with metadata := oldField.frame.metadata.setIfInBounds 16 4}
  code := oldField.code ++ #[
    ⟨⟨"setinstancevariable",2,[.word 1,.word 2]⟩,6,none⟩,
    ⟨⟨"definedivar",8,[.word 1,.word 3,.word 9]⟩,9,none⟩]}

namespace Storage
open Site.Exec.Reassignment
private def v (n : Nat) := word "setlocal_WC_0" n
private def frameWith (states : ByteArray) : IBF.Frame :=
  {missing.frame with metadata := #[1,0,1], locals := #[0,1,2,3,4], states}
-- Slots 1 and 4 differ across a byte boundary. Slot 0 is an argument.
private def twice : Body :=
  {missing with
    frame := frameWith ⟨#[9,2]⟩,
    code := #[⟨v 6,0,none⟩,⟨v 3,2,none⟩,⟨v 6,4,none⟩,⟨v 3,6,none⟩]}
private def once : Body :=
  {missing with
    frame := frameWith ⟨#[5,1]⟩,
    code := #[⟨v 6,0,none⟩,⟨⟨"setlocal",0,[.word 3,.word 0]⟩,2,none⟩]}
private def used (x : Body) (slot : Nat) : Image :=
  rawImage atoms #[x, {missing with frame := {missing.frame with captures := #[(slot,0)]}}]
private def enabled := [Reassignment.name,Jumps.name]
#guard changes twice once == [1,4]
#guard !allowed [] twice once
#guard allowed enabled twice once && allowed enabled once twice
#guard !allowed enabled twice {once with code := twice.code}
#guard !allowed enabled twice {once with frame := frameWith ⟨#[5,5]⟩} -- padding
#guard !allowed enabled twice {once with frame := frameWith ⟨#[1,1]⟩} -- undefined
#guard !allowed enabled twice {once with frame := frameWith ⟨#[13,1]⟩} -- reserved
#guard !allowed enabled twice {once with frame := frameWith ⟨#[5]⟩}
#guard !allowed enabled twice {once with frame := {once.frame with metadata := #[1,0,2]}}
#guard !allowed enabled twice {once with
  code := #[⟨v 6,0,none⟩,⟨⟨"setlocal",0,[.word 3,.word 1]⟩,2,none⟩]}
#guard screen enabled (used twice 2) (used once 2)
#guard screen enabled (used twice 1) (used twice 1)
#guard !screen enabled (used twice 1) (used once 1)
#guard !screen enabled (used twice 4) (used once 4)
#guard !screen enabled (used twice 3) (used once 4)
#guard !screen enabled (used twice 1) (used once 3)
#guard !screen enabled (used twice 3) (used once 2)
#guard answers (used once 2) [(0,2,2),(0,2,3),(1,2,0)] == [some (some 0),none,none]
#guard answers (used twice 4) [(0,4,4)] != answers (used once 4) [(0,4,4)]
end Storage

private def packed := Caches.pack cacheUsers
#guard decide (Caches.restore packed = cacheUsers)
#guard (packed.code.map (Caches.slot ·.label)).all (· == some Caches.token)
#guard decide (packed.code[3]? = some ⟨⟨"definedivar",8,[.word 1,.word Caches.token,.word 9]⟩,9,none⟩)
#guard let shared := {cacheUsers with code := cacheUsers.code.setIfInBounds 1 ⟨cacheA,3,none⟩}
       decide (Caches.pack shared = shared)
#guard let sparse := {oldField with frame := cacheUsers.frame}
       decide (Caches.pack sparse = sparse)
#guard !(Caches.project ["pure:@field"] (rawImage ivars #[packed])).isSome
#guard !Caches.enabled ["pure:@@foo","truthy:@foo"]
#guard Caches.enabled ["pure:@foo"]
#guard (Caches.project ["pure:@field"] (rawImage ivars #[cacheUsers])).isSome

-- The last cache belongs to an ensure compiled before the body.
private def rotated : Body := {cacheUsers with
  code := #[⟨cacheB,0,none⟩,
            ⟨⟨"getinstancevariable",0,[.word 0,.word 2]⟩,3,none⟩,
            ⟨⟨"setinstancevariable",2,[.word 1,.word 3]⟩,6,none⟩,
            ⟨⟨"definedivar",8,[.word 1,.word 0,.word 9]⟩,9,none⟩]}
#guard ((Caches.pack rotated).code.map (Caches.slot ·.label)).all (· == some (Caches.token+1))
#guard decide (Caches.restore (Caches.pack rotated) = rotated)
#guard !(Caches.project ["pure:@field"] (rawImage ivars #[Caches.pack rotated])).isSome
#guard let overlap := {rotated with code := rotated.code.setIfInBounds 1 ⟨cacheB,3,none⟩}
       decide (Caches.pack overlap = overlap)
#guard let bad := {rotated with code := rotated.code.setIfInBounds 0 ⟨cacheA,0,none⟩}
       decide (Caches.pack bad = bad)

-- A different allocator start can affect several bodies independently.
-- Losing it or swapping the starts would defeat the inverse.
private def mixedCaches := rawImage ivars #[cacheUsers,rotated,oldField]
#guard (Caches.project [Jumps.name] mixedCaches).any fun v =>
  v.cacheKeys == #[none,some (Caches.token+1),none] &&
  (v.bodies[1]?).any (fun b => Caches.derived b && (Caches.slots b).all (· == Caches.token)) &&
  decide (Caches.recover [Jumps.name] v = mixedCaches) &&
  !decide (Caches.recover [Jumps.name] {v with cacheKeys := #[]} = mixedCaches) &&
  !decide (Caches.recover [Jumps.name] {v with cacheKeys := v.cacheKeys.swapIfInBounds 0 1} = mixedCaches) &&
  (Caches.project [Jumps.name] v).isNone
#guard (Caches.project [Elision.name] mixedCaches).any fun v =>
  decide (Caches.recover [Elision.name] v = mixedCaches)
#guard (Caches.project ["pure:@field"] mixedCaches).any fun v =>
  v.cacheKeys.isEmpty && decide (v.bodies[1]? = some (Caches.pack rotated))
#guard (Caches.anchor (Caches.withCount (Caches.pack rotated) 3)).isNone
#guard (Caches.anchor rotated).isNone

-- A change in cache count must be justified independently by
-- every instruction on both sides. The layout comparison is just
-- the frame precheck. It cannot justify a change to an operation.
private def fewerSites := Caches.pack oldField
#guard Caches.derived fewerSites
#guard Caches.derived packed
#guard Caches.derived (Caches.pack rotated)
#guard Caches.enabled [Elision.name]
#guard Caches.enabled [Jumps.name]
#guard Jumps.layout packed fewerSites
#guard !Jumps.layout cacheUsers oldField
#guard !Jumps.layout cacheUsers fewerSites
#guard !Jumps.layout packed oldField
#guard !Jumps.layout (Caches.withCount packed 5) fewerSites
#guard !Jumps.layout packed (Caches.withCount fewerSites 3)
#guard !Jumps.layout packed {fewerSites with frame := {fewerSites.frame with states := ⟨#[1]⟩}}
#guard !Jumps.layout packed {fewerSites with frame := {fewerSites.frame with
         metadata := fewerSites.frame.metadata.setIfInBounds 17 1}}
#guard !Caches.derived {packed with code := packed.code.setIfInBounds 0 ⟨cacheA,0,none⟩}
#guard !Caches.derived {packed with code := packed.code.pop}
#guard !Caches.derived {packed with
  code := packed.code.setIfInBounds 0 ⟨⟨"getinstancevariable",1,[.word 0,.word (Caches.token+1)]⟩,0,none⟩}

-- The raw references in the two ranges are identical. All operands
-- of the relocated version must still select the signed endpoints.
private def rangeLits : Site.Pool := #[Offsets.immediate (-3),Offsets.immediate 2,
  ⟨73,#[0,3,1,0,1],ByteArray.empty⟩,⟨73,#[0,3,1,0,0],ByteArray.empty⟩]
private def relocated : Option (Array Nat × Site.Pool) :=
  let extra := Offsets.extra ["array-index"] rangeLits
  Site.slots rangeLits extra (Offsets.ranges rangeLits #[] (atoms ++ extra))
#guard relocated.any fun (ids,q) => preserves rangeLits q ids &&
  ids[2]?.any (fun i => decide (Offsets.decode q i = some (.range 2 false,-3))) &&
  ids[3]?.any (fun i => decide (Offsets.decode q i = some (.range 2 true,-3))) &&
  !preserves rangeLits q (ids.swapIfInBounds 0 1)
#guard !(ArrayIndex.Form.range 0 true).uniform 2
#guard (ArrayIndex.Form.range 0 false).uniform 2
#guard !(ArrayIndex.Form.range (-1) true).uniform 2
#guard (ArrayIndex.Form.range (-2) true).uniform 2
#guard (ArrayIndex.Form.range 123456789 true).uniform 123456790
#guard !(ArrayIndex.Form.range 123456789 true).uniform 123456791
#guard !ArrayIndex.Form.item.uniform 0

-- A check of a hand-supplied identity schedule, independent of the
-- search. The call, its class, the retained value and all entries matter.
private def sameArgs := ["identity:Integer:itself"]
private def samePool := atoms ++ Identity.extra sameArgs
private def selfCall : Identity.Change :=
  ⟨duration.load,⟨"Integer",.constant (.integer 1)⟩,[.test .ifNil,.invoke ⟨atoms.size,"itself"⟩],[]⟩

private def retained : Body :=
  {guardedCall false with code := #[⟨duration.load,0,none⟩,⟨plain "leave",1,none⟩],size := 2}

private def identities (q : Identity.Change) : Plan :=
  [⟨0,0,.identity q 7 1⟩,⟨7,1,.same⟩,⟨8,2,.endPC⟩]

#guard Exec.validate Identity.mode sameArgs samePool (guardedCall false) retained (identities selfCall)
#guard !Exec.validate Identity.mode [] samePool (guardedCall false) retained (identities selfCall)
#guard !Exec.validate Identity.mode sameArgs samePool (guardedCall true) retained (identities selfCall)
#guard !Exec.validate Identity.mode ["identity:String:itself"] samePool (guardedCall false) retained
  (identities {selfCall with info := ⟨"String",.constant (.integer 1)⟩})
#guard !Exec.validate Identity.mode sameArgs samePool (guardedCall false) retained
  (identities {selfCall with info := ⟨"Integer",.constant (.integer 0)⟩})
#guard !Exec.validate Identity.mode sameArgs samePool (guardedCall false) retained
  (identities {selfCall with info := ⟨"Integer",.returned "one"⟩})
#guard !Exec.validate Identity.mode sameArgs samePool (guardedCall false) retained
  (identities {selfCall with left := [.invoke ⟨atoms.size,"itself"⟩]})
#guard !Exec.validate Identity.mode sameArgs samePool
  {guardedCall false with frame := {retained.frame with optional := optional 4}}
  {retained with frame := {retained.frame with optional := optional 1}} (identities selfCall)
#guard !Identity.consistent (sameArgs ++ ["returns:itself:Array"])
#guard Identity.consistent (sameArgs ++ ["returns:itself:Integer"])
#guard !Identity.consistent ["returns:convert:Array","returns:convert:String"]
#guard !Stack.Standard.only 4096 sameArgs

-- An array element can be selected from either end, but a count
-- equal to the number of preceding stores is not enough when there
-- is no rest field. Reject optional entries and jumps over any step.
open Stack.Unpack in
private def unpacked (flags := 1) : Body :=
  {formal with
    frame := {formal.frame with optional := .empty}
    code := #[⟨flag,0,none⟩,⟨word "splatarray" 1,2,none⟩,⟨(Form.mk 1 flags 0).op,4,none⟩,
      ⟨word "setlocal_WC_0" 3,7,none⟩,⟨(Form.mk 2 3 0).op,9,none⟩,
      ⟨word "setlocal_WC_0" 3,12,none⟩,⟨word "setlocal_WC_0" 3,14,none⟩,
      ⟨word "setlocal_WC_0" 4,16,none⟩,⟨plain "leave",18,none⟩]
    size := 19}

private def postPath (b : Body) := Stack.Unpack.trace b 9
private def bypass (pc : Nat) := {unpacked with code := unpacked.code.push ⟨plain "jump",19,some pc⟩}
private def postField (b : Body) := Stack.Unpack.select b 14 (word "setlocal_WC_0" 3)
#guard (postPath unpacked).map (·.readPC 9) == some 0
#guard (postPath unpacked).map (·.slot) == some 1
#guard (postPath unpacked).map (·.view [.integer 1,.nil,.integer 2]) == some [.nil,.integer 2]
#guard postField unpacked == some ⟨9,⟨2,3,0⟩,2⟩
#guard (Stack.Unpack.select unpacked 16 (word "setlocal_WC_0" 4)).isNone
#guard (postPath (unpacked 0)).isNone
#guard (postPath (unpacked 4)).isNone
#guard [2,4,7,9].all fun pc => (postPath (bypass pc)).isNone
#guard (postField (bypass 12)).isNone
#guard (postField {unpacked with frame := {unpacked.frame with optional := optional 12}}).isNone
#guard (postPath {unpacked with code := unpacked.code.setIfInBounds 3 ⟨plain "dup",7,none⟩}).isNone
#guard Stack.Unpack.Model.layout ⟨2,3,0⟩ [.integer 7] 12 == [.ref 12,.integer 7,.nil]

private def projectedFields : List (Claim NumberInput) :=
  [⟨0,18,.mk (.slot 1 (.stored false [(14,.field 0 ⟨9,⟨2,3,0⟩,2⟩)] [])) false .positive⟩]
#guard Dependencies.numbers.inputs projectedFields == []
#guard Dependencies.numbers.contextual projectedFields
#guard (Dependencies.numbers.required formal projectedFields).isNone
#guard Dependencies.numbers.contextual (formalInputs ++ projectedFields)
#guard Dependencies.numbers.inputs (formalInputs ++ projectedFields) == [1]
#guard !Dependencies.numbers.contextual formalInputs

-- The alias key is for validating a specific getglobal. A symbol
-- used in any other position must retain its original index.
private def globalArgs := ["global-alias:$!:$err","global-alias:$ERROR_INFO:$err"]
private def symbolTable := atoms ++ Globals.extra globalArgs
private def errorRead : Globals.Read := ⟨atoms.size,atoms.size+2,0,false⟩
#guard errorRead.valid globalArgs symbolTable
#guard !errorRead.valid (globalArgs.drop 1) symbolTable
#guard !({errorRead with shorthand := true} : Globals.Read).valid globalArgs symbolTable
#guard !({errorRead with second := errorRead.first} : Globals.Read).valid globalArgs symbolTable
#guard !(Globals.Read.mk 0 1 0 false).valid globalArgs symbolTable
#guard Globals.parse "global-alias:$::$LOAD_PATH" == some (symbol "$:",symbol "$LOAD_PATH")
#guard Globals.parse "global-alias:$,:$OFS" == some (symbol "$,",symbol "$OFS")
#guard Globals.parse "program-name-alias" == some Globals.program

private def readImage (l : Label) : Body :=
  {formal with frame := {frame 0 0 0 with optional := .empty, handlers := #[], locals := #[]}
               code := #[⟨l,0,none⟩,⟨plain "leave",2,none⟩]
               size := 3}
private def globalPair (l : Label) :=
  (Site.pair Globals.mode globalArgs symbolTable (readImage (errorRead.label false)) (readImage l)).isSome
#guard globalPair (errorRead.label true)
#guard !globalPair {errorRead.label true with event := 1}
#guard !globalPair {errorRead.label true with opcode := "setglobal"}
#guard !globalPair {errorRead.label true with opcode := "putobject"}
#guard !globalPair (word "getglobal" (atomId (symbol "$0")))

-- Literal ranges are distinct pool records. The start, inclusive
-- bit, endpoint and frozen representation all constrain the proof.
private def frozenRange (start stop : Nat) (exclude : Nat := 0) : IBF.Literal :=
  ⟨73,#[0,3,start,stop,exclude],.empty⟩
private def endpoints (a : Nat := 0) (b : Nat := 0) (exclude : Nat := 0) :=
  #[small,large,minusOne,nilValue,frozenRange a 2,frozenRange b 3 exclude]
#guard Stack.Ranges.fixed (endpoints) 4 == some 12
#guard Stack.Ranges.fixed (endpoints 2 2) 4 == some (-1)
#guard (Stack.Ranges.fixed (endpoints 1 0) 4).isNone
#guard (Stack.Ranges.fixed (endpoints 0 0 1) 4).isNone
#guard (Stack.Ranges.fixed (endpoints 3 3) 4).isNone
#guard (Stack.Ranges.fixed (endpoints 7 7) 4).isNone
#guard (Stack.Ranges.fixed ((endpoints).set! 2 small) 4).isNone
#guard (Stack.Ranges.fixed ((endpoints).set! 3 minusOne) 4).isNone
#guard (Stack.Ranges.fixed ((endpoints).set! 4 {frozenRange 0 2 with tag := 9}) 4).isNone
#guard (Stack.Ranges.fixed ((endpoints).pop) 4).isNone

-- The declaration names the dispatch shape, including positional arity.
private def invoke (flags n block : Nat) : Label :=
  ⟨"send",0,[.call (atoms.size+1) flags n [],.word block]⟩

#guard ReturnLaw.matchesCall pool "n/0/blockarg" (invoke 2 0 0)
#guard ReturnLaw.matchesCall pool "n/1/blockarg" (invoke 6 1 0)
#guard !ReturnLaw.matchesCall pool "n/0/blockarg" (invoke 2 0 1)
#guard !ReturnLaw.matchesCall pool "n/0/blockarg" (invoke 0 0 1)
#guard !ReturnLaw.matchesCall pool "n/0/block" (invoke 2 0 0)
#guard !ReturnLaw.matchesCall pool "n" (invoke 2 0 0)
#guard !ReturnLaw.matchesCall pool "n/1" (invoke 6 1 0)
#guard !ReturnLaw.matchesCall pool "n/1/blockarg" (invoke 7 1 0)
#guard !ReturnLaw.matchesCall pool "n/1/blockarg" (invoke 2 0 0)
#guard !ReturnLaw.matchesCall #[symbol "n/0/blockarg"] "n/0/blockarg" ⟨"send",0,[.call 1 16 0 [],.word 0]⟩
#guard (Reads.positional pool (invoke 2 0 0)).isNone
#guard ReturnLaw.matchesCall pool "n" (invoke 28 0 0)
#guard ReturnLaw.matchesCall pool "n/2" (invoke 20 2 0)
#guard ReturnLaw.matchesCall pool "n/0/block" (invoke 4 0 2)
#guard ReturnLaw.matchesCall pool "n/2/block" (invoke 0 2 2)
#guard !ReturnLaw.matchesCall pool "n/1" (invoke 28 1 0)
#guard !ReturnLaw.matchesCall pool "n" (invoke 0 0 2)
#guard !ReturnLaw.matchesCall pool "n/2" (invoke 0 2 2)
#guard !ReturnLaw.matchesCall pool "n/1/block" (invoke 0 2 2)
#guard !ReturnLaw.matchesCall pool "n/2/block" (invoke 0 2 0)
#guard !ReturnLaw.matchesCall pool "n/1/block" (invoke 1 1 2)
#guard !ReturnLaw.matchesCall #[symbol "n/2"] "n/2" ⟨"send",0,[.call 1 16 0 [],.word 0]⟩
#guard !ReturnLaw.matchesCall pool "n/2" ⟨"send",0,[.call (atoms.size+1) 16 2 [0],.word 0]⟩

namespace Redirected

-- Removing the second dup/branchnil changes the address of the first
-- nil edge. Each skipped target requires its own normal return.
private def first := invoke 28 0 0
private def second : Label := ⟨"send",0,[.call (atoms.size+2) 16 0 [],.word 0]⟩
private def headOps : Array Op := #[
  ⟨plain "putself",0,none⟩,⟨first,1,none⟩,⟨plain "dup",4,none⟩,
  ⟨plain "branchnil",5,some 10⟩,⟨second,7,none⟩]
private def base : Body :=
  ⟨#[],{frame 0 0 0 with optional := .empty,handlers := #[],locals := #[]},headOps ++
    #[⟨send "to_s" 0,10,none⟩,⟨plain "leave",13,none⟩],14⟩
private def extra : Body :=
  {base with size := 17,code := headOps.setIfInBounds 3 ⟨plain "branchnil",5,some 16⟩ ++ #[
    ⟨plain "dup",10,none⟩,⟨plain "branchnil",11,some 16⟩,
    ⟨send "to_s" 0,13,none⟩,⟨plain "leave",16,none⟩]}
private def laws := ["non-nil:n","non-nil:condition"]
private def route (left right : Body) :=
  ((Site.pair Fallthrough.mode laws pool left right).bind fun c =>
    schedule left right c.hints).getD []
private def proofPlan := route base extra
private def ok (body := extra) (args := laws) :=
  Exec.validate Fallthrough.mode args pool base body proofPlan
private def alter (i : Nat) (v : Op) :=
  {extra with code := extra.code.setIfInBounds i v}

#guard ok extra
#guard Exec.validate Fallthrough.mode laws pool extra base (route extra base)
#guard !ok extra ["non-nil:n"]
#guard !ok extra ["non-nil:condition"]
#guard !ok extra ["non-false:n","non-nil:condition"]
#guard !ok (alter 1 ⟨second,1,none⟩)
#guard !ok (alter 3 ⟨plain "branchunless",5,some 16⟩)
#guard !ok (alter 3 ⟨plain "branchnil",5,none⟩)
#guard !ok (alter 4 ⟨first,7,none⟩)
#guard !ok (alter 5 ⟨plain "nop",10,none⟩)
#guard !ok (alter 6 ⟨plain "branchif",11,some 16⟩)
#guard !ok (alter 7 ⟨second,13,none⟩)
#guard !ok {extra with frame := {extra.frame with optional := optional 4}}
#guard !ok {extra with frame := {extra.frame with handlers := #[1,3,0,11,16,0]}}
-- A changed destination can also be the only difference. Evidence
-- from the second call cannot justify this edge.
private def moved :=
  {base with code := base.code.setIfInBounds 3 ⟨plain "branchnil",5,some 13⟩}
#guard Exec.validate Fallthrough.mode ["non-nil:n"] pool base moved (route base moved)
#guard !Exec.validate Fallthrough.mode ["non-nil:condition"] pool base moved (route base moved)

end Redirected

private def nestedBlock (parent : Nat) : Body :=
  {a with frame := {a.frame with metadata :=
    (a.frame.metadata.setIfInBounds 0 2).setIfInBounds 11 parent}}

private def withBlocks (leaf : Body) : Image := (rawImage pool #[a,nestedBlock 1,leaf])
private def blocks := withBlocks (nestedBlock 2)
private def kept : Plan := [⟨0,0,.skip ⟨invoke 0 0 2,"n/0/block",.nonNil,[],[.ifNil],false⟩ 3 6⟩]
#guard Blocks.check blocks blocks 0 kept
#guard !Blocks.check blocks blocks 2 kept
#guard !Blocks.check blocks (withBlocks {nestedBlock 2 with size := 91}) 0 kept
#guard !Blocks.check blocks (withBlocks (nestedBlock 1)) 0 kept
#guard !Blocks.check (withBlocks (nestedBlock 3)) (withBlocks (nestedBlock 3)) 0 kept

-- A positional read checks every push and call, including nested
-- arguments. No send consumes values below the original receiver.
private def fixedArg := plain "putobject_INT2FIX_1_"
private def innerArg := word "getlocal_WC_0" 3
private def arguments := [fixedArg,innerArg,invoke 16 0 0,invoke 16 2 0]
private def moreArgs := [plain "putself",fixedArg,invoke 20 1 0,invoke 16 1 0]
#guard Reads.methods pool 0 arguments == some ["n","n/2"]
#guard Reads.methods pool 0 moreArgs == some ["n/1","n/1"]
#guard Reads.methods pool 0 (arguments ++ arguments) == some ["n","n/2","n","n/2"]
#guard (Reads.methods pool 0 arguments.tail).isNone
#guard (Reads.methods pool 0 (fixedArg :: arguments)).isNone
#guard (Reads.methods pool 0 (arguments ++ [innerArg])).isNone
#guard (Reads.methods pool 0 [invoke 16 1 0,fixedArg]).isNone
#guard (Reads.methods pool 0 [fixedArg,invoke 0 1 2]).isNone
#guard (Reads.methods pool 0 [fixedArg,invoke 17 1 0]).isNone
#guard (Reads.methods pool 0 [word "dupstring" 0,invoke 16 1 0]).isNone
#guard (Reads.methods pool 0 [word "setlocal_WC_0" 3,invoke 16 1 0]).isNone
#guard (Reads.methods pool 0 [word "getlocal_WC_0" 2,invoke 16 1 0]).isNone

private def capturedVar := word "getlocal_WC_1" 5 1
private def reread := word "getlocal_WC_1" 5
private def deepVar (level slot : Nat) : Label := ⟨"getlocal",0,[.word slot,.word level]⟩
private def parentName (l r : Label) := (Reads.input l r).request pool a
#guard (parentName capturedVar reread).isSome
#guard (parentName capturedVar (word "getlocal_WC_1" 4)).isNone
#guard (parentName capturedVar (deepVar 2 5)).isNone
#guard (parentName capturedVar (word "getlocal_WC_0" 5)).isNone
#guard (parentName (deepVar 3 7) (deepVar 3 7)).isSome
#guard (parentName (deepVar 3 7) (deepVar 3 8)).isNone
#guard (parentName (deepVar 3 7) (deepVar 2 7)).isNone
#guard (Reads.capture? (deepVar 0 8)).isNone
#guard (Reads.capture? (deepVar 8 2)).isNone
#guard (Reads.methods pool 0 [reread,deepVar 2 7,invoke 16 2 0]).isSome
#guard (Reads.methods pool 0 [word "setlocal_WC_1" 5,invoke 16 1 0]).isNone

-- Piece data in a search hint is never trusted. Check both the claimed
-- expansion and the code that produces a retained dynamic operand.
private def oneBytes := Pieces.bytes "1"
private def withOne := atoms.push ⟨69,#[1,1],"1".toUTF8⟩
private def onePiece := Pieces.Part.render (plain "putobject_INT2FIX_1_") oneBytes
private def hole := Pieces.Part.dynamic (#[load] ++ convert)
private def joined : Pieces.Change :=
  ⟨[onePiece,hole], .concat [.text (word "putobject" atoms.size) oneBytes,hole]⟩
private def pieceOK (q : Pieces.Change) := q.valid ["literal-interpolation"] withOne
#guard pieceOK joined
#guard !joined.valid [] withOne
#guard !pieceOK {joined with before := [.render zero oneBytes,hole]}
#guard !pieceOK {joined with before := [hole,onePiece]}
#guard !pieceOK {joined with before := [.render (plain "putobject_INT2FIX_1_" 1) oneBytes,hole]}
#guard !pieceOK {joined with after := .concat [.text (word "putobject" 0) oneBytes,hole]}
#guard !(Pieces.Part.dynamic (#[plain "dup"] ++ convert)).valid withOne
#guard !(Pieces.Part.dynamic (#[load,load] ++ convert)).valid withOne
#guard !(Pieces.Part.dynamic #[load]).valid withOne
#guard (Pieces.copy withOne (word "dupstring" atoms.size)) == some oneBytes
#guard (Pieces.copy withOne (word "dupchilledstring" atoms.size)).isNone
#guard (Pieces.copy withOne (word "putobject" atoms.size)).isNone
#guard (Pieces.copy (atoms.push ⟨69,#[2,1],"1".toUTF8⟩) (word "dupstring" atoms.size)).isNone

private def nestedLits : Site.Pool := #[symbol "a",symbol "b",⟨199,#[0,1,0],.empty⟩]
#guard (Site.slots nestedLits #[symbol "b",symbol "a"]
    #[⟨199,#[atoms.size+1,atoms.size,atoms.size+1],.empty⟩]).any fun (ids,q) =>
  preserves nestedLits q ids && !preserves nestedLits q (ids.swapIfInBounds 0 1) &&
    !preserves nestedLits (q.setIfInBounds (atoms.size+2) ⟨199,#[atoms.size+1,atoms.size,atoms.size],.empty⟩) ids
#guard (Site.slots #[symbol "a",symbol "a"] #[symbol "a"]).isNone

-- Equal payloads in distinct IBF slots do not imply the same reference.
private def copies : Site.Pool := nestedLits ++
  #[⟨199,#[0,1,0],.empty⟩,⟨199,#[2,2,3],.empty⟩]
private def manySlots := Site.slots copies #[symbol "b",symbol "a"]
    #[⟨199,#[atoms.size+1,atoms.size,atoms.size+1],.empty⟩]
#guard manySlots.any fun (ids,q) =>
  let m := atoms.size+2
  ids[2]? == some m && ids[3]? == some (m+1) && q[m]? == q[m+1]? &&
  q[m+2]? == some ⟨199,#[m,m,m+1],.empty⟩ && LiteralIndex.unique ids &&
  preserves copies q ids && !LiteralIndex.unique (ids.setIfInBounds 3 m) &&
  !preserves copies q (ids.setIfInBounds 3 m)
#guard LiteralIndex.find (LiteralIndex.make copies) ⟨199,#[0,1,0],.empty⟩ == some 2
#guard LiteralIndex.find (LiteralIndex.make copies) ⟨199,#[0,1,1],.empty⟩ == none
#guard LiteralIndex.find (LiteralIndex.make copies) ⟨71,#[0,1,0],.empty⟩ == none

#guard Pieces.Elements.quoted [35,123,120,125] == some [34,92,35,123,120,125,34]
#guard Pieces.Elements.quoted [0] == none
#guard Pieces.Elements.quoted [127] == none
#guard Pieces.Elements.render nestedLits [] (word "duparray" 2) == some (Pieces.bytes "[:a, :b, :a]")
#guard Pieces.Elements.render nestedLits [zero] (word "duparray" 2) == none
#guard Pieces.Elements.render nestedLits [zero] (word "newarray" 2) == none
#guard Pieces.Elements.render nestedLits [load] (word "newarray" 1) == none
#guard Pieces.Elements.render nestedLits [plain "putnil"] (word "newarray" 1) == some (Pieces.bytes "[nil]")
#guard Pieces.Elements.render nestedLits [] (word "newarray" 0) == some (Pieces.bytes "[]")

private def noEndpoints : Site.Pool := #[nilValue,⟨73,#[0,3,0,0,1],.empty⟩]
#guard Pieces.display noEndpoints (.ref 1) == some (Pieces.bytes "...")
#guard Pieces.Elements.inspect noEndpoints (.known (.ref 1)) == some (Pieces.bytes "nil...nil")

-- Pair duplicated returns to a shared tail. Both branches must reach
-- that tail with the same value. Mutations bypass the search procedure.
namespace ExtraJumps
private def localFrame := {frame 0 0 0 with optional := .empty,handlers := #[]}
private def one := plain "putobject_INT2FIX_1_"
private def left : Body :=
  ⟨#[],localFrame,#[
      ⟨flag,0,none⟩,⟨plain "branchunless",2,some 6⟩,
      ⟨zero,4,none⟩,⟨plain "leave",5,none⟩,
      ⟨one,6,none⟩,⟨plain "leave",7,none⟩],8⟩
private def right : Body :=
  ⟨#[],localFrame,#[
      ⟨flag,0,none⟩,⟨plain "branchunless",2,some 7⟩,
      ⟨zero,4,none⟩,⟨plain "jump",5,some 8⟩,
      ⟨one,7,none⟩,⟨plain "leave",8,none⟩],9⟩
private def chain : Body :=
  ⟨#[],localFrame,#[
      ⟨flag,0,none⟩,⟨plain "branchunless",2,some 9⟩,
      ⟨zero,4,none⟩,⟨plain "jump",5,some 7⟩,
      ⟨plain "jump",7,some 10⟩,⟨one,9,none⟩,⟨plain "leave",10,none⟩],11⟩

private def graph := (Jumps.discover left right).getD ⟨[],[]⟩
private def accepts (b : Body) (g := graph) := Jumps.check left b g
private def change (i : Nat) (op : Op) := {right with code := right.code.setIfInBounds i op}
private def image (b : Body) : Image := (rawImage pool #[b])

#guard accepts right && graph.extra == [5]
#guard ((Jumps.discover left chain).map (·.extra)) == some [5,7]
#guard Jumps.accept Jumps.mode [Jumps.name] (image left) (image right)
#guard !Jumps.accept Jumps.mode [] (image left) (image right)
#guard !Jumps.accept Jumps.mode ["literal-interpolation"] (image left) (image right)
#guard !Jumps.accept 4096 [Jumps.name,"literal-interpolation"] (image left) (image right)
#guard !Jumps.accept 64 [Jumps.name] (image left) (image right)
#guard !accepts right {graph with extra := []}
#guard !accepts right {graph with extra := [5,6]}
#guard !accepts right {graph with extra := [2,5]}
#guard !accepts right {graph with extra := [5,8]}
#guard !accepts right {graph with plan := graph.plan.filter (·.y != 7)}
#guard !accepts (change 1 ⟨plain "branchif",2,some 7⟩)
#guard !accepts (change 1 ⟨plain "branchunless",2,some 8⟩)
#guard !accepts (change 2 ⟨one,4,none⟩)
#guard !accepts (change 3 ⟨plain "jump" 1,5,some 8⟩)
#guard !accepts (change 3 ⟨plain "jump",5,none⟩)
#guard !accepts (change 3 ⟨plain "jump",5,some 0⟩)
#guard !accepts (change 3 ⟨plain "jump",5,some 5⟩)
#guard !accepts (change 3 ⟨plain "jump",5,some 7⟩)
#guard !accepts (change 3 ⟨plain "jump",5,some 10⟩)
#guard !accepts (change 4 ⟨zero,7,none⟩)
#guard !accepts {right with frame := {localFrame with states := ⟨#[2]⟩}}
#guard !accepts {right with frame := {localFrame with optional := optional 7}}
#guard !accepts {right with frame := {localFrame with handlers := #[1,3,0,7,8,0]}}
#guard !accepts {right with code := right.code.push ⟨plain "leave",6,none⟩}

-- Several copies of one tail can meet one shared copy. Each
-- outcome must choose the original effect. No result contract.
private def swapped : Body := {left with code := #[
  ⟨flag,0,none⟩,⟨plain "branchif",2,some 6⟩,
  ⟨one,4,none⟩,⟨plain "leave",5,none⟩,
  ⟨zero,6,none⟩,⟨plain "leave",7,none⟩]}
private def flipOK (b : Body) (args := [Elision.name]) :=
  Elision.accept 4096 args (image left) (image b)
#guard flipOK swapped
#guard !flipOK swapped []
#guard !flipOK swapped [Jumps.name]
#guard !flipOK {swapped with code := swapped.code.setIfInBounds 1 ⟨plain "branchnil",2,some 6⟩}
#guard !flipOK {swapped with code := swapped.code.setIfInBounds 1 ⟨plain "branchunless",2,some 6⟩}
#guard !flipOK {swapped with code := swapped.code.setIfInBounds 2 ⟨zero,4,none⟩}
#guard !flipOK {swapped with code := swapped.code.setIfInBounds 4 ⟨one,6,none⟩}

-- The inverse layout has a left-hand jump. The jump-only route
-- cannot silence any of the conditionals, even if more flags exist.
private def moveBack (a : Body) (args := [Jumps.name]) :=
  Elision.accept Jumps.mode args (image a) (image left)
#guard moveBack right
#guard moveBack chain
#guard !moveBack right []
#guard !moveBack right [Elision.name]
#guard !moveBack swapped [Jumps.name,Elision.name]
#guard !moveBack (change 3 ⟨plain "jump",5,some 5⟩)
#guard !moveBack (change 3 ⟨plain "jump",5,some 0⟩)
#guard !moveBack (change 3 ⟨plain "jump",5,some 7⟩)
#guard !moveBack (change 3 ⟨plain "jump" 2,5,some 8⟩)
#guard !moveBack (change 1 ⟨plain "branchif",2,some 7⟩)
#guard !moveBack (change 2 ⟨one,4,none⟩)
#guard !moveBack {right with frame := {localFrame with optional := optional 7}}
#guard !moveBack {right with frame := {localFrame with handlers := #[1,3,0,7,8,0]}}

-- Even a row reached by no ordinary successor must pair exactly.
private def gap (b : Body) (target : Nat) (first := plain "putnil") : Body :=
  {b with size := b.size+4, code := b.code ++ #[
    ⟨first,b.size,none⟩,⟨plain "pop",b.size+1,none⟩,⟨plain "jump",b.size+2,some target⟩]}

#guard (Jumps.discover (gap left 6) (gap right 7)).isSome
#guard (Jumps.discover (gap left 6) (gap right 7 zero)).isNone
#guard (Jumps.discover (gap left 6) (gap right 8)).isNone
#guard (Jumps.discover (gap left 6) right).isNone
#guard (Jumps.discover left (gap right 7)).isNone

-- One arm can reach the shared predicate via the extra jump. The
-- other reaches it directly. Neither may borrow the other's proof.
private def bothLeft : Body :=
  ⟨#[],localFrame,#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 11⟩,
    ⟨load,4,none⟩,⟨zero,6,none⟩,⟨send ">" 1,7,none⟩,⟨plain "leave",10,none⟩,
    ⟨load,11,none⟩,⟨zero,13,none⟩,⟨send ">" 1,14,none⟩,⟨plain "leave",17,none⟩],18⟩
private def shared : Body :=
  ⟨#[],localFrame,#[
    ⟨flag,0,none⟩,⟨plain "branchunless",2,some 6⟩,
    ⟨plain "jump",4,some 6⟩,⟨load,6,none⟩,
    ⟨send "positive?" 0,8,none⟩,⟨plain "leave",11,none⟩],12⟩
private def mixed : Jumps.Policy := ⟨4096,Jumps.name :: args,pool⟩
private def mix := (Jumps.proposeWith mixed bothLeft shared).getD ⟨[],[]⟩
private def allowed (g : Jumps.Chart) := Jumps.checkWith mixed bothLeft shared g

#guard allowed mix && mix.extra == [4]
#guard mix.used == (Jumps.mode ||| 128)
#guard !Jumps.check bothLeft shared mix
#guard !Jumps.checkWith {mixed with args := [Jumps.name,"numeric-predicates"]} bothLeft shared mix
#guard !allowed {mix with extra := [4,8]}
#guard !allowed {mix with plan := mix.plan.filter (·.x != 13)}
#guard !allowed {mix with plan := mix.plan.map fun t => if t.x == 13 then {t with part := .same} else t}
#guard !Jumps.checkWith mixed
  {bothLeft with code := bothLeft.code.setIfInBounds 8 ⟨send "<" 1,14,none⟩} shared mix
#guard !Jumps.checkWith mixed bothLeft
  {shared with code := shared.code.setIfInBounds 2 ⟨plain "jump",4,some 11⟩} mix
#guard !Jumps.checkWith mixed bothLeft {shared with frame := {localFrame with
  metadata := localFrame.metadata.setIfInBounds 19 4}} mix

private def vm (fault : Bool) : Runtime Unit :=
  ⟨fun _ _ _ => .error .invalid,fun s =>
    if fault && s.stack == [.integer 0] then .error (.raised (.ref 9) s) else .ok s⟩

private def host (fault : Bool) : Stack.Host Unit :=
  ⟨fun _ => vm fault,fun _ _ _ => .error,fun _ v _ => v,
    fun _ v s => .ok (.raised v s),fun _ _ _ _ => (),fun _ _ _ s _ => (s.locals,()),{}⟩

private def observeJump (b : Body) (condition fault : Bool) (omitted : List Nat) :=
  let s : State Unit := ⟨[],#[.nil,.bool condition],.nil,()⟩
  let start := Stack.start 0 0 s
  let real := Stack.run (image b) (host fault) 20 start
  let seen := Jumps.visible (image b) (host fault) (fun _ => omitted) start 20
  let value := match real.top.place with
    | .done (.returned v _) => some v
    | _ => none
  (value,real.top.history,seen)

#guard observeJump left true false [] == (some (.integer 0),[.poll [.integer 0]],[.poll [.integer 0]])
#guard observeJump right true false [5] ==
  (some (.integer 0),[.poll [.integer 0],.poll [.integer 0]],[.poll [.integer 0]])
#guard observeJump right false false [5] == observeJump left false false []
#guard (observeJump chain true false [5,7]).2.2 == (observeJump left true false []).2.2
-- Dropping a poll mark never suppresses a delivered interrupt.
#guard (observeJump left true true []).1 == some (.integer 0)
#guard observeJump right true true [5] == (none,[.unwind (.ref 9),.poll [.integer 0]],[.unwind (.ref 9)])

end ExtraJumps

namespace Pruned
private def rules := [Elision.name,"truthy:n"]
private def policy (decls := rules) : Jumps.Policy := ⟨4096,decls,pool⟩
private def start : Array Op := #[⟨plain "putself",0,none⟩,⟨invoke 28 0 0,1,none⟩]
private def source : Body :=
  ⟨#[],{frame 0 0 0 with handlers := #[], optional := .empty},start ++ #[
    ⟨plain "dup",4,none⟩,⟨plain "branchif",5,some 12⟩,⟨plain "pop",7,none⟩,
    ⟨plain "putself",8,none⟩,⟨invoke 28 0 0,9,none⟩,⟨plain "leave",12,none⟩],13⟩
private def short := {source with code := start.push ⟨plain "leave",4,none⟩, size := 5}
private def stmt : Body := {source with code := start ++ #[
    ⟨plain "branchif",4,some 11⟩,⟨plain "putself",6,none⟩,
    ⟨invoke 28 0 0,7,none⟩,⟨plain "pop",10,none⟩,
    ⟨plain "putnil",11,none⟩,⟨plain "leave",12,none⟩]}
private def stmt' : Body := {short with code := start ++ #[
    ⟨plain "pop",4,none⟩,⟨plain "putnil",5,none⟩,⟨plain "leave",6,none⟩],size := 7}
private def proposal (a b : Body) := (Elision.discover (policy) a b).getD []
private def plan := proposal source short
private def verifies (a b : Body) (w := plan) (left := [5]) (right : List Nat := []) (args := rules) :=
  Elision.check (policy args) a b w left right
private def change (i : Nat) (op : Op) := {source with code := source.code.setIfInBounds i op}

#guard verifies source short
#guard verifies short source (proposal short source) [] [5]
#guard verifies stmt stmt' (proposal stmt stmt') [4]
#guard verifies stmt' stmt (proposal stmt' stmt) [] [4]
#guard !verifies source short plan [] []
#guard !verifies source short plan [1,5]
#guard !verifies source short plan [5] [4]
#guard !verifies source short plan [4]
#guard !verifies source short plan [5] [] ["truthy:n"]
#guard !verifies source short plan [5] [] [Elision.name]
#guard !verifies source short plan [5] [] [Elision.name,"non-nil:n"]
#guard !verifies source short plan [5] [] [Elision.name,"non-false:n"]
#guard !verifies (change 1 ⟨invoke 16 0 0,1,none⟩) short
#guard !verifies (change 2 ⟨plain "pop",4,none⟩) short
#guard !verifies (change 3 ⟨plain "branchunless",5,some 12⟩) short
#guard !verifies (change 3 ⟨plain "branchif",5,some 8⟩) short
#guard !verifies (change 3 ⟨plain "branchif",5,some 1⟩) short
#guard !verifies (change 3 ⟨plain "branchif",5,some 13⟩) short
#guard !verifies (change 7 ⟨plain "nop",12,none⟩) short
#guard !verifies source short (⟨4,4,.same⟩ :: plan)
#guard !verifies {source with frame := {source.frame with optional := optional 8}}
  {short with frame := {short.frame with optional := optional 4}}
#guard !verifies {source with frame := {source.frame with handlers := #[1,3,0,12,8,0]}}
  {short with frame := {short.frame with handlers := #[1,3,0,4,4,0]}}
-- The fallback cannot be reached from the producer. Modifying it is
-- harmless, but an independently reachable edge into it is fatal.
#guard verifies (change 6 ⟨invoke 16 0 0,9,none⟩) short
private def incoming (body : Body) (target : Nat) : Body :=
  let shift := fun op : Op => {op with pc := op.pc+5, dest := op.dest.map (· + 5)}
  {body with code := #[⟨plain "putself",0,none⟩,⟨plain "dup",1,none⟩,
    ⟨plain "branchif",2,some (5+target)⟩,⟨plain "pop",4,none⟩] ++ body.code.map shift, size := body.size+5}
private def inject (target : Nat) :=
  let a := incoming source target
  let b := incoming short 4
  verifies a b (proposal a b) [10]
#guard inject 12
#guard !inject 8
#guard !inject 4
#guard !inject 5
#guard !inject 9
#guard verifies {source with frame := {source.frame with handlers := #[1,3,0,12,12,0]}}
  {short with frame := {short.frame with handlers := #[1,3,0,4,4,0]}}

end Pruned

namespace ChoiceTests

private def policy : Jumps.Policy := ⟨4096,[Elision.name],pool⟩
private def original : Body := ⟨#[],{frame 0 0 0 with handlers := #[],optional := .empty},#[
  ⟨load,0,none⟩,⟨plain "branchunless",2,some 8⟩,⟨load,4,none⟩,
  ⟨plain "jump",6,some 9⟩,⟨plain "putnil",8,none⟩,⟨plain "leave",9,none⟩],10⟩
private def result : Body := {original with code := #[
  ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchif",3,some 7⟩,
  ⟨plain "pop",5,none⟩,⟨plain "putnil",6,none⟩,⟨plain "leave",7,none⟩],size := 8}
private def other (b : Body) (i : Nat) (op : Op) := {b with code := b.code.setIfInBounds i op}
private def terminal : Body := {original with code := #[
  ⟨load,0,none⟩,⟨plain "branchunless",2,some 7⟩,⟨load,4,none⟩,
  ⟨plain "leave",6,none⟩,⟨plain "putnil",7,none⟩,⟨plain "leave",8,none⟩],size := 9}
private def propose (a : Body) := (Elision.discover policy a result).getD []
private def plan := propose original
private def check (a := original) (b := result) (w := plan) (before := [2,6]) (after := [3]) :=
  Elision.check policy a b w before after

#guard check original
#guard Elision.due original true plan [2,6] == [2]
#guard Elision.due result false plan [3] == []
#guard check terminal result (propose terminal) [2]
#guard Elision.due result false (propose terminal) [3] == [3]
#guard !check (other original 0 ⟨flag,0,none⟩)
#guard !check (other original 1 ⟨plain "branchunless",2,some 4⟩)
#guard !check (other original 1 ⟨plain "branchif",2,some 8⟩)
#guard !check (other original 2 ⟨flag,4,none⟩)
#guard !check (other original 3 ⟨plain "jump",6,some 8⟩)
#guard !check (other original 3 ⟨plain "jump",6,some 0⟩)
#guard !check (other original 4 ⟨zero,8,none⟩)
#guard !check original (other result 1 ⟨plain "putnil",2,none⟩)
#guard !check original (other result 2 ⟨plain "branchif",3,some 6⟩)
#guard !check original (other result 2 ⟨plain "branchunless",3,some 7⟩)
#guard !check original (other result 3 ⟨plain "dup",5,none⟩)
#guard !check original (other result 4 ⟨zero,6,none⟩)
#guard !check original result plan [2]
#guard !check original result plan [6]
#guard !check original result plan [2,6] []
#guard !check original result plan [2,6] [3,7]
#guard !check original result (⟨4,0,.same⟩ :: plan)
#guard !check {original with frame := {original.frame with optional := optional 6}}
  {result with frame := {result.frame with optional := optional 3}}

end ChoiceTests

namespace AnswerTests

private def values := pool ++ #[⟨242,#[20],ByteArray.empty⟩,⟨243,#[0],ByteArray.empty⟩]
private def yes := word "putobject" pool.size
private def no := word "putobject" (pool.size+1)
private def decls := [Elision.name,"boolean:n"]
private def policy (args := decls) : Jumps.Policy := ⟨4096,args,values⟩
private def start : Array Op := #[⟨plain "putself",0,none⟩,⟨invoke 28 0 0,1,none⟩]
private def castBody (t f : Label) (join := false) : Body :=
  ⟨#[],{frame 0 0 0 with handlers := #[],optional := .empty},start ++
    (if join then #[⟨plain "branchunless",4,some 10⟩,⟨t,6,none⟩,⟨plain "jump",8,some 12⟩,
        ⟨f,10,none⟩,⟨plain "leave",12,none⟩]
      else #[⟨plain "branchunless",4,some 9⟩,⟨t,6,none⟩,⟨plain "leave",8,none⟩,
        ⟨f,9,none⟩,⟨plain "leave",11,none⟩]),
      if join then 13 else 12⟩
private def old := castBody yes no
private def short : Body := {old with code := start.push ⟨plain "leave",4,none⟩,size := 5}
private def inverse : Body := {old with code := start ++ #[
  ⟨Predicate.Unary.negate.call,4,none⟩,⟨plain "leave",7,none⟩],size := 8}
private def choose (a b : Body) (args := decls) := (Elision.discover (policy args) a b).getD []
private def plan := choose old short
private def accepts (a := old) (b := short) (w := plan) (args := decls) (marks := [4]) :=
  Elision.check (policy args) a b w marks []
private def replace (a : Body) (i : Nat) (op : Op) := {a with code := a.code.setIfInBounds i op}

#guard accepts old
#guard !accepts old short plan [Elision.name,"truthy:n"]
#guard !accepts old short plan [Elision.name,"boolean:n/1"]
#guard !accepts old short plan ["boolean:n"]
#guard !accepts old short plan decls []
#guard !accepts (castBody no yes)
#guard !accepts (castBody yes yes)
#guard !accepts (castBody no no)
#guard !accepts (castBody yes (plain "putnil"))
#guard !accepts (replace old 1 ⟨invoke 16 1 0,1,none⟩)
#guard !accepts (replace old 2 ⟨plain "branchunless",4,some 8⟩)
#guard !accepts (replace old 2 ⟨plain "branchif",4,some 9⟩)
#guard !accepts (replace old 4 ⟨plain "pop",8,none⟩)
#guard !accepts (replace old 6 ⟨plain "pop",11,none⟩)
#guard !accepts old (replace short 1 ⟨invoke 16 1 0,1,none⟩)
#guard !accepts old short (⟨6,1,.same⟩ :: plan)
private def joined := castBody yes no true
private def allArgs := Jumps.name :: decls
private def merged := choose joined short allArgs
#guard accepts joined short merged allArgs [4,8]
#guard !accepts joined short merged allArgs [4]
#guard !accepts joined short merged decls [4,8]
#guard !accepts (replace joined 4 ⟨plain "jump",8,some 4⟩) short merged allArgs [4,8]
#guard Elision.due joined true merged [4,8] == [4,8]
private def negative := castBody no yes
private def invert := [Elision.name,"boolean-negation"]
private def opposite := choose negative inverse invert
#guard accepts negative inverse opposite invert
#guard !accepts negative inverse opposite decls
#guard !accepts old inverse opposite invert
#guard !accepts negative (replace inverse 2 ⟨Predicate.Unary.nilTest.call,4,none⟩) opposite invert

-- An && chain shares the last load of false on the original
-- side. Every certificate is checked again after a mutation, even
-- when the producer and the rest of the file are unchanged.
private def chain : Body := {old with code := start ++ #[
  ⟨plain "branchunless",4,some 15⟩,⟨plain "putself",6,none⟩,⟨invoke 28 0 0,7,none⟩,
  ⟨plain "branchunless",10,some 15⟩,⟨yes,12,none⟩,⟨plain "leave",14,none⟩,
  ⟨no,15,none⟩,⟨plain "leave",17,none⟩],size := 18}
private def andThen : Body := {old with code := start ++ #[
  ⟨plain "dup",4,none⟩,⟨plain "branchunless",5,some 12⟩,⟨plain "pop",7,none⟩,
  ⟨plain "putself",8,none⟩,⟨invoke 28 0 0,9,none⟩,⟨plain "leave",12,none⟩],size := 13}
private def paths := choose chain andThen
private def checkPaths (w := paths) (a := chain) (b := andThen) :=
  Elision.check (policy) a b w (Elision.marks a true w) (Elision.marks b false w)
private def mutate (f : Decision.Cut → Decision.Cut) := paths.map fun t =>
  match t.part with
  | .decision d i j => {t with part := .decision (f d) i j}
  | _ => t
private def alter (f : Decision.Path → Decision.Path) :=
  mutate fun d => {d with paths := d.paths.map f}

#guard checkPaths paths
#guard !checkPaths (mutate fun d => {d with paths := d.paths.tail})
#guard !checkPaths (mutate fun d => {d with paths := d.paths.reverse})
#guard !checkPaths (mutate fun d => {d with gate := .any})
#guard !checkPaths (alter fun p => {p with input := .bool true})
#guard !checkPaths (alter fun p => {p with left := p.left.tail})
#guard !checkPaths (alter fun p => {p with left := p.left.dropLast})
#guard !checkPaths (alter fun p => {p with right := p.right.tail})
#guard !checkPaths (alter fun p => {p with right := p.right.dropLast})
#guard !checkPaths (alter fun p => {p with right := ⟨4,.pop⟩ :: p.right})
#guard !checkPaths paths (replace chain 2 ⟨plain "branchunless",4,some 12⟩)
#guard !checkPaths paths (replace chain 8 ⟨yes,15,none⟩)
#guard !checkPaths paths chain (replace andThen 3 ⟨plain "branchif",5,some 12⟩)
#guard !checkPaths paths chain (replace andThen 3 ⟨plain "branchunless",5,some 8⟩)
#guard !checkPaths paths chain (replace andThen 4 ⟨plain "dup",7,none⟩)
#guard !Elision.check (policy) chain andThen paths (Elision.marks chain true paths) []

-- A nil crosses the guard and falls through the branchif. The
-- non-nil path invokes n and may take it. That second poll is paired
-- with the old jump and may deliver on both sides.
private def prefixNil : Array Op := #[⟨load,0,none⟩,⟨plain "dup",2,none⟩,
  ⟨plain "branchnil",3,some 8⟩,⟨invoke 28 0 0,5,none⟩]
private def safeOld : Body := {old with code := prefixNil ++ #[
  ⟨plain "branchunless",8,some 14⟩,⟨yes,10,none⟩,⟨plain "jump",12,some 16⟩,
  ⟨no,14,none⟩,⟨plain "leave",16,none⟩],size := 17}
private def safeNew : Body := {old with code := prefixNil ++ #[
  ⟨plain "dup",8,none⟩,⟨plain "branchif",9,some 14⟩,⟨plain "pop",11,none⟩,
  ⟨no,12,none⟩,⟨plain "leave",14,none⟩],size := 15}
private def guardPlan := choose safeOld safeNew
private def guardOK (a := safeOld) (b := safeNew) (w := guardPlan) :=
  Elision.check (policy) a b w (Elision.marks a true w) (Elision.marks b false w)
private def requiredAfter := Elision.due safeNew false guardPlan (Elision.marks safeNew false guardPlan)
#guard guardOK safeOld
#guard (Elision.marks safeNew false guardPlan).contains 9
#guard requiredAfter == [3]
#guard !(Elision.due safeOld true guardPlan (Elision.marks safeOld true guardPlan)).contains 12
#guard !guardOK (replace safeOld 2 ⟨plain "branchunless",3,some 8⟩)
#guard !guardOK safeOld (replace safeNew 2 ⟨plain "branchnil",3,some 12⟩)
#guard !guardOK safeOld (replace safeNew 2 ⟨plain "branchunless",3,some 8⟩)
#guard !guardOK safeOld (replace safeNew 5 ⟨plain "branchif",9,some 12⟩)
#guard !guardOK safeOld (replace safeNew 6 ⟨plain "dup",11,none⟩)
#guard !Elision.check (policy) safeOld safeNew guardPlan (Elision.marks safeOld true guardPlan) [9]
#guard Decision.polls [⟨3,.test .ifNil 8⟩] [.nil] == [3]
#guard Decision.polls [⟨3,.test .ifNil 8⟩] [.bool false] == []
#guard Decision.polls [⟨3,.test .ifFalse 8⟩] [.bool false] == [3]

-- On the nil arm a send can yield false. Both tests consume it, but
-- only the skipped branchnil is quiet. The synchronized branch can
-- still transfer control to its handler.
private def sym := word "putobject" (atoms.size+1)
private def consent := [Elision.name,"nil-result:n/sym/condition:false"]
private def optionalSend : Body := {old with code := #[
  ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchnil",3,some 10⟩,
  ⟨sym,5,none⟩,⟨invoke 16 1 0,7,none⟩,⟨plain "branchunless",10,some 15⟩,
  ⟨yes,12,none⟩,⟨plain "leave",14,none⟩,⟨no,15,none⟩,⟨plain "leave",17,none⟩],size := 18}
private def unconditional : Body := {old with code := #[
  ⟨load,0,none⟩,⟨sym,2,none⟩,⟨invoke 16 1 0,4,none⟩,⟨plain "branchunless",7,some 12⟩,
  ⟨yes,9,none⟩,⟨plain "leave",11,none⟩,⟨no,12,none⟩,⟨plain "leave",14,none⟩],size := 15}
private def dispatchPlan := choose optionalSend unconditional consent
private def dispatchOK (w := dispatchPlan) (a := optionalSend) (b := unconditional)
    (args := consent) :=
  Elision.check (policy args) a b w (Elision.marks a true w) (Elision.marks b false w)
private def vary (f : Decision.Path → Decision.Path) := dispatchPlan.map fun t =>
  match t.part with
  | .decision d i j => {t with part := .decision {d with paths := d.paths.map f} i j}
  | _ => t

#guard dispatchOK dispatchPlan
#guard Elision.due optionalSend true dispatchPlan (Elision.marks optionalSend true dispatchPlan) == [3]
#guard Elision.due unconditional false dispatchPlan (Elision.marks unconditional false dispatchPlan) == []
#guard !dispatchOK (vary fun p => {p with joint := none})
#guard !dispatchOK (vary fun p => {p with joint := p.joint.map fun t => {t with y := 4}})
#guard !dispatchOK (vary fun p => {p with right := p.right.dropLast})
#guard !dispatchOK (vary fun p => {p with right := p.right.tail})
#guard !dispatchOK dispatchPlan (replace optionalSend 0 ⟨flag,0,none⟩)
#guard !dispatchOK dispatchPlan (replace optionalSend 2 ⟨plain "branchnil",3,some 12⟩)
#guard !dispatchOK dispatchPlan optionalSend (replace unconditional 1 ⟨word "putobject" atoms.size,2,none⟩)
#guard !dispatchOK dispatchPlan optionalSend (replace unconditional 2 ⟨invoke 16 1 2,4,none⟩)
#guard !dispatchOK dispatchPlan optionalSend (replace unconditional 3 ⟨plain "branchif",7,some 12⟩)
#guard !dispatchOK dispatchPlan optionalSend (replace unconditional 3 ⟨plain "branchunless",7,some 9⟩)
#guard !dispatchOK dispatchPlan optionalSend unconditional consent.tail
#guard !dispatchOK dispatchPlan optionalSend unconditional [Elision.name,"nil-result:n/sym/n:false"]
#guard !dispatchOK dispatchPlan optionalSend unconditional [Elision.name,"nil-result:n/sym/condition:true"]
#guard !Elision.check (policy consent) optionalSend unconditional dispatchPlan [3] []

-- When nil, the two branchunless instructions take their own, known
-- edge together. Only live receivers may reach the second read.
private def guardedSend : Body := {old with code := #[
  ⟨load,0,none⟩,⟨plain "branchunless",2,some 16⟩,⟨load,4,none⟩,
  ⟨sym,6,none⟩,⟨invoke 16 1 0,8,none⟩,⟨plain "branchunless",11,some 16⟩,
  ⟨yes,13,none⟩,⟨plain "leave",15,none⟩,⟨no,16,none⟩,⟨plain "leave",18,none⟩],size := 19}
private def guardedArgs := "non-false:local:n" :: consent
private def replayPlan := choose guardedSend unconditional guardedArgs
private def viaSafe := choose guardedSend optionalSend guardedArgs
private def replayOK (w := replayPlan) (a := guardedSend) (b := unconditional)
    (args := guardedArgs) :=
  Elision.check (policy args) a b w (Elision.cutMarks a b true w) (Elision.cutMarks a b false w)
private def editReplay (f : Decision.Path → Decision.Path) := replayPlan.map fun t =>
  match t.part with
  | .decision d i j => {t with part := .decision {d with paths := d.paths.map f} i j}
  | _ => t

#guard replayOK replayPlan
#guard replayOK viaSafe guardedSend optionalSend
#guard Elision.due guardedSend true replayPlan (Elision.cutMarks guardedSend unconditional true replayPlan) == []
#guard Elision.due unconditional false replayPlan (Elision.cutMarks guardedSend unconditional false replayPlan) == []
#guard Elision.due optionalSend false viaSafe (Elision.cutMarks guardedSend optionalSend false viaSafe) == [3]
#guard !replayOK (editReplay fun p => {p with again := none})
#guard !replayOK (editReplay fun p => {p with again := some (true,8)})
#guard !replayOK (editReplay fun p => {p with again := p.again.map fun t => (!t.1,t.2)})
#guard !replayOK (editReplay fun p => {p with joint := none})
#guard !replayOK (editReplay fun p => {p with joint := p.joint.map fun t => {t with x := 11}})
#guard !replayOK replayPlan (replace guardedSend 2 ⟨flag,4,none⟩)
#guard !replayOK replayPlan (replace guardedSend 1 ⟨plain "branchunless",2,some 13⟩)
#guard !replayOK replayPlan guardedSend (replace unconditional 1 ⟨word "putobject" atoms.size,2,none⟩)
#guard !replayOK replayPlan guardedSend unconditional consent
#guard !replayOK replayPlan guardedSend unconditional guardedArgs.dropLast

private def template (l : Label) : Body := {old with code := #[
  ⟨l,0,none⟩,⟨⟨"expandarray",0,[.word 4,.word 0]⟩,2,none⟩,
  ⟨plain "pop",5,none⟩,⟨plain "pop",6,none⟩,⟨plain "pop",7,none⟩,⟨plain "leave",8,none⟩],size := 9}
private def member (a : Body) (j : Nat) (flags := 0) := Id.run do
  let f : Stack.Unpack.Field := ⟨2,⟨4,flags,0⟩,j⟩
  return (Stack.Unpack.packed nestedLits a f).map fun q => q.value f

#guard member (template (word "putobject" 2)) 1 == some (.ref 1)
#guard member (template (word "duparray" 2)) 2 == some (.ref 0)
#guard member (template (word "putobject" 2)) 3 == some .nil
#guard member (template (word "putobject" 2)) 4 1 == none
#guard member (template (word "putobject" 2)) 0 3 == none
#guard member (template (word "putobject" 1)) 0 == none
#guard member (template (word "duphash" 2)) 0 == none
#guard member (replace (template (word "putobject" 2)) 4 ⟨plain "jump",7,some 2⟩) 0 == none
#guard ((List.range 12).map fun i => Stack.Lineage.fromStack i (word "opt_reverse" 9)) ==
  [8,7,6,5,4,3,2,1,0,9,10,11].map fun j => some (.stack j)

-- The first nil test is taken for nil. The second branchnil has
-- the same label but never polls given the postcondition on n.
private def predicateArgs := [Elision.name,"nil-comparison","non-nil:n"]
private def beforeTests : Body := {old with code := #[
  ⟨load,0,none⟩,⟨plain "putnil",2,none⟩,⟨Predicate.Unary.eqNil.call,3,none⟩,
  ⟨plain "branchunless",6,some 10⟩,⟨plain "putnil",8,none⟩,⟨plain "leave",9,none⟩,
  ⟨load,10,none⟩,⟨invoke 16 0 0,12,none⟩,⟨invoke 16 0 0,15,none⟩,⟨plain "leave",18,none⟩],size := 19}
private def afterTests : Body := {old with code := #[
  ⟨load,0,none⟩,⟨plain "dup",2,none⟩,⟨plain "branchnil",3,some 14⟩,
  ⟨invoke 16 0 0,5,none⟩,⟨plain "dup",8,none⟩,⟨plain "branchnil",9,some 14⟩,
  ⟨invoke 16 0 0,11,none⟩,⟨plain "leave",14,none⟩],size := 15}
private def predicatePlan := choose beforeTests afterTests predicateArgs
private def exactOK (w := predicatePlan) (args := predicateArgs) (a := beforeTests) (b := afterTests) :=
  replayOK w a b args
private def mutateRows (f : List Decision.Path → List Decision.Path) := predicatePlan.map fun t =>
  match t.part with
  | .decision d i j => {t with part := .decision {d with paths := f d.paths} i j}
  | _ => t

#guard exactOK predicatePlan
#guard exactOK (choose afterTests beforeTests predicateArgs) predicateArgs afterTests beforeTests
#guard Elision.due beforeTests true predicatePlan (Elision.cutMarks beforeTests afterTests true predicatePlan) == [6]
#guard Elision.due afterTests false predicatePlan (Elision.cutMarks beforeTests afterTests false predicatePlan) == [3]
#guard !exactOK (mutateRows fun ps => ps.filter fun p => p.input != .bool false)
#guard !exactOK (mutateRows fun ps => ps.map fun p => if p.input == .bool false then {p with again := none} else p)
#guard !exactOK predicatePlan predicateArgs.dropLast
#guard !exactOK predicatePlan [Elision.name,"non-nil:n"]
#guard !exactOK predicatePlan [Elision.name,"nil-comparison","non-false:n"]
#guard !exactOK predicatePlan predicateArgs (replace beforeTests 2 ⟨Predicate.Unary.neNil.call,3,none⟩)
#guard !exactOK predicatePlan predicateArgs beforeTests (replace afterTests 5 ⟨plain "branchunless",9,some 14⟩)
#guard !exactOK predicatePlan predicateArgs beforeTests (replace afterTests 6 ⟨invoke 16 1 0,11,none⟩)
#guard Decision.applyTest .eqNil [.nil,.bool false,.other] == some [.bool false,.other]
#guard Decision.applyTest .neNil [.nil,.bool false,.other] == some [.bool true,.other]
#guard Decision.applyTest .nilTest [.bool false] == some [.bool false]
#guard Decision.applyTest .eqNil [.bool false,.other] == none
#guard Decision.applyTest .caseNil [.nil] == none
#guard Decision.applyTest .nilTest [] == none

end AnswerTests

namespace HoistTests

private def info := {frame 0 0 0 with handlers := #[],optional := .empty}
private def old : Body := ⟨#[],info,#[
  ⟨flag,0,none⟩,⟨plain "branchunless",2,some 11⟩,⟨load,4,none⟩,⟨zero,6,none⟩,
  ⟨send "+" 1,7,none⟩,⟨plain "leave",10,none⟩,⟨load,11,none⟩,
  ⟨plain "putobject_INT2FIX_1_",13,none⟩,⟨send "+" 1,14,none⟩,⟨plain "leave",17,none⟩],18⟩
private def moved : Body := ⟨#[],info,#[
  ⟨load,0,none⟩,⟨flag,2,none⟩,⟨plain "branchunless",4,some 9⟩,⟨zero,6,none⟩,
  ⟨plain "jump",7,some 10⟩,⟨plain "putobject_INT2FIX_1_",9,none⟩,
  ⟨send "+" 1,10,none⟩,⟨plain "leave",13,none⟩],14⟩
private def decls := [Elision.name,Jumps.name,"stable-read:local:n"]
private def policy (args := decls) : Jumps.Policy := ⟨4096,args,pool⟩
private def found := (Elision.discover (policy decls) old moved).getD []
private def accepts (x := old) (y := moved) (w := found) (args := decls) (left := [2]) (right := [4,7]) :=
  Elision.check (policy args) x y w left right

-- Recheck the hoisted operand on both exits, the temporary frame
-- bound, the new poll locations and the branch direction.
#guard accepts old
#guard !(Hoist.height (word "topn" 1) 1).isSome
#guard Hoist.height (word "topn" 1) 2 == some 3
#guard !(Hoist.height (plain "pop") 0).isSome
#guard !(Hoist.height (word "setlocal_WC_0" 3) 1).isSome
#guard !accepts old moved found [Elision.name,Jumps.name,"stable-read:local:condition"]
#guard !accepts old moved found [Elision.name,"stable-read:local:n"]
#guard !accepts old moved found decls [] [4,7]
#guard !accepts old moved found decls [2] [4]
#guard !accepts old moved found decls [2,4] [4,7]
#guard !accepts {old with code := old.code.setIfInBounds 6 ⟨flag,11,none⟩}
#guard !accepts {old with code := old.code.setIfInBounds 2 ⟨flag,4,none⟩}
#guard !accepts old {moved with code := moved.code.setIfInBounds 2 ⟨plain "branchif",4,some 9⟩}
#guard !accepts old {moved with code := moved.code.setIfInBounds 2 ⟨plain "branchunless",4,some 10⟩}
#guard !accepts old {moved with code := moved.code.setIfInBounds 1 ⟨load,2,none⟩}
#guard !accepts old {moved with code := moved.code.setIfInBounds 6 ⟨send "-" 1,10,none⟩}
#guard !accepts old {moved with frame := {info with locals := info.locals.reverse}}
#guard !accepts old {moved with frame := {info with optional := optional 2}}

end HoistTests

end BodyTests
