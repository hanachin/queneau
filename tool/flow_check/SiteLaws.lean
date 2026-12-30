import SitePieces

/-! Certificates for contiguous, single-entry replacements. Search uses
    the first differing label as a hint. Validation checks both full
    instruction templates, all other records and every incoming edge. -/
namespace Site
open Flow

def builtin (name : String) : Bool :=
  ["ArgumentError","StandardError","NotImplementedError","RuntimeError","TypeError",
   "IndexError","RangeError","ZeroDivisionError","IOError","EOFError"].contains
    (name.stripPrefix "::")

def producer (p : Pool) (f : Body) (l : Label) : Option String := do
  match l with
  | ⟨"getlocal_WC_0",_,[.word i]⟩ =>
    guard (3 ≤ i && i < f.frame.locals.size + 3)
    sym p (← f.frame.locals[f.frame.locals.size+2-i]?)
  | ⟨"getlocal_WC_1",_,[.word i]⟩ =>
    guard (3 ≤ i && i < f.outer.size + 3)
    sym p (← f.outer[f.outer.size+2-i]?)
  | ⟨"getinstancevariable",_,[.word id,.word _]⟩ => sym p id
  | ⟨"send",_,[.call (i+1) flags _ [],.word 0]⟩ =>
    guard ([16,20,28].contains flags)
    sym p i
  | _ => none

-- A path restricts an existing named numeric declaration. It does not
-- supply a runtime type or identify the implementation of a method.
namespace FileNumber

def path (p : Pool) (b : Body) : Option String := do
  let lit ← p[← b.frame.metadata[7]?]?
  guard (lit.tag == 69 && lit.fields == #[1,1])
  String.fromUTF8? lit.bytes

def term (file name : String) := "file-number:" ++ file ++ ":" ++ name

def enabled (args : List String) := args.any fun arg => "file-number:".toList.isPrefixOf arg.toList

def permit (args : List String) (p : Pool) (b : Body) (l : Label) : Option String := do
  guard (enabled args)
  let file ← path p b
  let name ← producer p b l
  let key := term file name
  guard (args.contains key)
  guard (key.splitOn ":" == ["file-number",file,name])
  return key

end FileNumber

def numericEnabled (args : List String) :=
  args.contains "numeric-predicates" || FileNumber.enabled args

-- Even an implicit numeric producer such as #size spends the global
-- declaration. A selected family or a named operand is not enough.
def ordinaryNumber (args : List String) (p : Pool) (b : Body) (l : Label) : Bool :=
  args.contains "numeric-predicates" && Id.run do
    if ["putobject_INT2FIX_0_","putobject_INT2FIX_1_"].contains l.opcode then return true
    if let ⟨"putobject",_,[.word i]⟩ := l then
      return p[i]?.any fun v => [4,10,21].contains (v.tag % 32)
    let some name := producer p b l | return false
    return args.contains ("number:" ++ name) ||
      (l.opcode == "send" && ["size","length","bytesize","arity","to_i"].contains name)

def numeric (args : List String) (p : Pool) (b : Body) (l : Label) : Bool :=
  ordinaryNumber args p b l || (FileNumber.permit args p b l).isSome

def text (args : List String) (p : Pool) (f : Body) (xs : Array Label) (leading : Bool) : Bool := Id.run do
  unless expression xs do return false
  let some l := xs.back? | return false
  let some name := producer p f l | return false
  return args.contains ("utf8:" ++ name) || (leading && args.contains ("string:" ++ name)) ||
    (leading && l.opcode == "send" && ["to_s","join","sub","gsub","ljust","rjust","tr"].contains name)

inductive Test where
  | zero | negative | positive
  deriving DecidableEq

def Test.op : Test → String
  | .zero => "==" | .negative => "<" | .positive => ">"
def Test.reverse : Test → Test
  | .zero => .zero | .negative => .positive | .positive => .negative

def Test.pred : Test → String
  | .zero => "zero?" | .negative => "negative?" | .positive => "positive?"

-- A comparison against zero and a predicate share their operand.
-- Split off the last send so both authorizations name exactly the
-- same producer, even if the receiver itself contains other calls.
structure OrderTest where
  inputs : Array Label
  call : Label
  test : Test

namespace OrderTest

def mode := Exchange.mode ||| 128

def expression (q : OrderTest) := q.inputs.push q.call

def exchange (q : OrderTest) : Exchange.Change :=
  let op := match q.test with
    | .positive => Exchange.Relation.lt
    | .negative => Exchange.Relation.gt
    | .zero => Exchange.Relation.eq
  ⟨plain "putobject_INT2FIX_0_",q.expression,op,false⟩

def valid (q : OrderTest) (args : List String) (p : Pool) (f : Body) : Bool :=
  numericEnabled args && q.call.opcode == "send" &&
    q.exchange.valid args p (producer p f) && numeric args p f q.call &&
    decide (p[atomId (symbol q.test.pred)]? = some (symbol q.test.pred))

end OrderTest

inductive Alias where
  | globalRead (q : Globals.Read)
  | hashKey
  | method (call : Methods.Call)

def Alias.inputs : Alias → Array Label
  | .method q => q.labels
  | _ => #[]

def Alias.label (second : Bool) : Alias → Label
  | .globalRead q => q.label second
  | .hashKey => send (if second then "key?" else "has_key?") 1
  | .method q => q.send second

inductive Slice where
  | dynamic (load : Label)
  | literal (slot event : Nat)

def Slice.range (endless : Bool) : Slice → Array Label
  | .dynamic l => #[l, if endless then plain "putnil" else word "putobject" (atomId minusOne),
                    word "newrange" 0]
  | .literal i e => #[word "putobject" (if endless then i+1 else i) e]

-- The right-hand instruction stream is constructed, not taken from the
-- proposed program. A Match can only use one of these templates.
inductive Rule where
  | interpolation (q : Pieces.Change)
  | offset (q : Offsets.Change)
  | exchange (q : Exchange.Group)
  | orderTest (q : OrderTest)
  | aliasRead (target : Alias) (back : Bool)
  | slice (source : Slice)
  | exception (load : Array Label) (argc : Nat)
  | number (load : Array Label) (test : Test)
  | reversed (load : Label) (event : Nat) (test : Test)
  | leading (lit : Label) (value : Array Label) (tail : Option Label)
  | trailing (value : Array Label) (lit : Label) (tail : Option Label)

def Rule.old : Rule → Array Label
  | .interpolation q => q.old
  | .offset q => q.old
  | .exchange q => q.before
  | .orderTest q => q.exchange.code false
  | .aliasRead target back => target.inputs ++ #[target.label back]
  | .slice src => src.range false ++ #[send "[]" 1]
  | .exception load n => load ++ #[send "new" n,send "raise" 1 20]
  | .number load t => load ++ #[plain "putobject_INT2FIX_0_",send t.op 1]
  | .reversed l event t => #[plain "putobject_INT2FIX_0_" event,l,send t.op 1]
  | .leading l v w => #[l] ++ v ++ #[send "+" 1] ++
      (match w with | none => #[] | some x => #[x,send "+" 1])
  | .trailing v l w => v ++ #[l,send "+" 1] ++
      (match w with | none => #[] | some x => #[x,send "+" 1])

def literalPart (l : Label) := {l with opcode := "putobject"}

def Rule.new : Rule → Array Label
  | .interpolation q => q.new
  | .offset q => q.new
  | .exchange q => q.after
  | .orderTest q => q.expression.push (send q.test.pred 0)
  | .aliasRead target back => target.inputs ++ #[target.label (!back)]
  | .slice src => src.range true ++ #[send "[]" 1]
  | .exception load n => load ++ #[send "raise" (n+1) 20]
  | .number load t => load.push (send t.pred 0)
  | .reversed l event t => #[{l with event},send t.reverse.pred 0]
  | .leading l v w => #[literalPart l] ++ v ++ convert ++
      (match w with
       | none => #[word "concatstrings" 2]
       | some x => #[literalPart x,word "concatstrings" 3])
  | .trailing v l w =>
    let event := (v[0]?.map Label.event).getD 0
    let rest := v.modify 0 (fun x => {x with event := 0})
    #[word "putobject" (atoms.size-1) event] ++ rest ++ convert ++ #[literalPart l] ++
      (match w with
       | none => #[word "concatstrings" 3]
       | some x => #[x] ++ convert ++ #[word "concatstrings" 4])

def Rule.mode : Rule → Nat
  | .interpolation .. => Pieces.mode
  | .offset .. => Offsets.mode
  | .exchange .. => 8388608
  | .orderTest .. => OrderTest.mode
  | .exception .. => 64
  | .number .. | .reversed .. => 128
  | .leading .. | .trailing .. => 256
  | .aliasRead (.globalRead q) _ => q.mode
  | .aliasRead .hashKey _ => 1024
  | .aliasRead (.method _) _ => 131072
  | .slice .. => 2048

-- A local in a reversed comparison with integer zero already needs
-- to be an integer at this very read under the named order contract.
-- Do not turn that fact into a general permission on its name.
def OrderedRead.pair (l : Label) (event : Nat) (t : Test) : OrderTest :=
  ⟨#[],{l with event},t.reverse⟩

def OrderedRead.valid (args : List String) (p : Pool) (b : Body)
    (l : Label) (event : Nat) (t : Test) : Bool :=
  match l with
  | ⟨"getlocal_WC_0",0,[.word (_+3)]⟩ =>
    args.contains "numeric-predicates" &&
      (pair l event t).exchange.valid args p (producer p b) &&
      decide (p[atomId (symbol t.reverse.pred)]? = some (symbol t.reverse.pred))
  | _ => false

def authorized (args : List String) (p : Pool) (f : Body) : Rule → Bool
  | .interpolation q => q.valid args p
  | .offset q => q.valid args p f
  | .exchange q => Exchange.valid q args p (producer p f)
  | .orderTest q => q.valid args p f
  | .aliasRead (.method call) _ => call.valid args p
  | .aliasRead (.globalRead q) _ => q.valid args p
  | .aliasRead .. => true
  | .slice (.dynamic l) => (producer p f l).isSome
  | .slice (.literal i _) => p[i]?.any fun v =>
    sliceStop p v == some false && decide (p[i+1]? = some (withStop v nilValue))
  | .exception load n => Id.run do
    let some self := load[0]? | return false
    unless self.opcode == "putself" do return false
    let some l := load[1]? | return false
    let some name := pathName p f l | return false
    unless builtin name || args.contains ("exception:" ++ name) do return false
    return (n == 0 && load.size == 2) || (n == 1 && expression (load.extract 2 load.size))
  | .number load _ => Id.run do
    let some first := load[0]? | return false
    unless numeric args p f first do return false
    return load.size == 1 || (load.size == 3 && load[1]? = some (plain "dup") &&
      load[2]?.any fun l => l.opcode == "setlocal_WC_0")
  | .reversed l event t =>
    (l.opcode == "getlocal_WC_0" && l.event == 0 && numeric args p f l) ||
      OrderedRead.valid args p f l event t
  | .leading l v w =>
    (utf8 p l).isSome && text args p f v true &&
      w.all (fun x => x.event == 0 && (utf8 p x).isSome)
  | .trailing v l w =>
    text args p f v false && l.event == 0 && (utf8 p l).isSome &&
      w.all (fun x => x.opcode == "getlocal_WC_0" && text args p f #[x] false)

-- The output of the exchange is literally the input of the
-- ordinary predicate rule, with the same operand above the frame.
theorem OrderTest.middle (q : OrderTest) :
    q.exchange.code true = (Rule.number q.expression q.test).old := by
  cases q with | mk xs l t => cases t <;> rfl

theorem OrderTest.permissions {q : OrderTest} {args p f}
    (ok : authorized args p f (.orderTest q)) :
    numericEnabled args ∧ q.call.opcode = "send" ∧
    q.exchange.valid args p (producer p f) ∧
    authorized args p f (.number #[q.call] q.test) := by
  simp only [authorized,OrderTest.valid,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨selected,send⟩,valid⟩,number⟩,_⟩ := ok
  exact ⟨selected,send,valid,by simp [authorized,number]⟩

-- A witness also splits into two individually authorized rules. The
-- predicate window starts at the final send, after the unchanged
-- receiver and arguments. No intermediate file enters the checker.
def OrderTest.swap (q : OrderTest) : Exchange.Group :=
  ⟨q.exchange.emit false,q.exchange.emit true,[⟨#[],q.exchange,#[]⟩]⟩

theorem OrderTest.components {q : OrderTest} {args p f}
    (ok : authorized args p f (.orderTest q)) :
    let first := Rule.exchange q.swap
    let last := Rule.number #[q.call] q.test
    authorized args p f first ∧ authorized args p f last ∧
      (Rule.orderTest q).old = first.old ∧ first.new = q.inputs ++ last.old ∧
      q.inputs ++ last.new = (Rule.orderTest q).new := by
  obtain ⟨_,_,valid,allowed⟩ := q.permissions ok
  refine ⟨?_,allowed,rfl,?_,?_⟩
  · simp [authorized,Exchange.valid,swap,valid,Series.links,Substitution.code]
  · change q.exchange.code true = _
    rw [q.middle]
    simp [Rule.old,expression]
  · exact Array.append_push (xs := q.inputs) (ys := #[q.call]) (a := send q.test.pred 0)

namespace OrderedRead
variable {args : List String} {p : Pool} {b : Body} {l : Label} {event : Nat} {t : Test}

theorem needed (ok : authorized args p b (.reversed l event t))
    (notNumeric : numeric args p b l = false) : valid args p b l event t := by
  simpa [authorized,notNumeric] using ok

theorem components (ok : valid args p b l event t) :
    let q := pair l event t
    let swap := Rule.exchange q.swap
    let pred := Rule.number #[q.call] t.reverse
    let r := Rule.reversed l event t
    "numeric-predicates" ∈ args ∧
      (∃ n name, l = word "getlocal_WC_0" (n+3) ∧ producer p b l = some name ∧
        ("integer-order:" ++ name) ∈ args ∧
        Exec.Stack.Operands.identify q.expression.toList.reverse = some (.slot n)) ∧
      authorized args p b swap ∧ r.old = swap.old ∧ swap.new = pred.old ∧ pred.new = r.new := by
  unfold valid at ok
  split at ok <;> try contradiction
  rename_i n
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨numeric,check⟩,_⟩ := ok
  have permission := check
  simp only [Exchange.Change.valid,Bool.and_eq_true] at permission
  have named := permission.1.1.2
  simp [Exchange.Change.declaration,OrderTest.exchange,OrderTest.expression,pair,
        Option.any_eq_true,Option.bind_eq_some_iff] at named
  obtain ⟨_,⟨name,got,rfl⟩,allow⟩ := named
  refine ⟨numeric,⟨n,name,rfl,?_,allow,rfl⟩,?_,?_,?_,?_⟩
  · simpa [producer,word] using got
  · simp [authorized,Exchange.valid,OrderTest.swap,check,Series.links,Substitution.code]
  all_goals cases t <;> rfl

end OrderedRead

namespace FileNumber

def operand : Rule → Option Label
  | .number load _ => load[0]?
  | .reversed l .. => some l
  | .orderTest q => some q.call
  | _ => none

-- A standalone declaration covers the numeric operand. In a combined
-- swap and predicate it still cannot discharge the integer-order law.
def terms (r : Rule) (file name : String) : List String :=
  match r with
  | .orderTest .. => [term file name,"integer-order:" ++ name]
  | _ => [term file name]

def required (p : Pool) (b : Body) (r : Rule) : Option (List String) := do
  let l ← operand r
  return terms r (← path p b) (← producer p b l)

-- Apply the two-sided check to the original instruction templates.
-- A temporary number: hint during search cannot turn this check off.
def aligned (args : List String) (p : Pool) (a b : Body) (r : Rule) : Bool :=
  match operand r with
  | none => true
  | some l => (permit args p a l).isNone ||
      decide (path p a = path p b ∧ producer p a l = producer p b l)

variable {args : List String} {p : Pool} {a b : Body} {l : Label} {r : Rule}

theorem path_source {file : String} (ok : path p a = some file) :
    ∃ index lit, a.frame.metadata[7]? = some index ∧ p[index]? = some lit ∧
      lit.tag = 69 ∧ lit.fields = #[1,1] ∧ String.fromUTF8? lit.bytes = some file := by
  simpa [path,guard,Option.bind_eq_some_iff,and_assoc] using ok

theorem bound {key : String} (ok : permit args p a l = some key) :
    ∃ file name, path p a = some file ∧ producer p a l = some name ∧
      key = term file name ∧ key ∈ args ∧
      key.splitOn ":" = ["file-number",file,name] := by
  simp [permit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,file,left,name,got,mem,parts,rfl⟩ := ok
  exact ⟨file,name,left,got,rfl,mem,parts⟩

theorem wide {name : String} (got : producer p a l = some name) :
    ordinaryNumber (("number:" ++ name) :: "numeric-predicates" :: args) p a l := by
  unfold ordinaryNumber
  simp only [List.contains_cons,beq_self_eq_true,Bool.true_or,Bool.or_true,Bool.true_and,Id.run]
  split
  · rfl
  split
  · contradiction
  · simp [got]
    rfl

-- Is the selected numeric evidence independent of the file grant?
-- On a reversed local, authorization tries a numeric read before the
-- order witness. Account for that same choice in the explanation.
def independent (args : List String) (p : Pool) (b : Body) (r : Rule) : Bool :=
  match r with
  | .number load _ => load[0]?.any (ordinaryNumber args p b)
  | .reversed l event t => ordinaryNumber args p b l ||
      ((permit args p b l).isNone && OrderedRead.valid args p b l event t)
  | .orderTest q => ordinaryNumber args p b q.call
  | _ => true

def comparison : Rule → Bool
  | .number .. | .reversed .. | .orderTest .. => true
  | _ => false

-- A declared name and a derivation through stores are different kinds
-- of evidence. A compiler-derived store has no file grant to display.
def declared (args : List String) (p : Pool) (b : Body) (r : Rule) : Option (List String) := do
  guard (!independent args p b r)
  let _ ← permit args p b (← operand r)
  required p b r

theorem needs_file (absent : "numeric-predicates" ∉ args) (target : comparison r) :
    independent args p a r = false := by
  have off : ∀ value, ordinaryNumber args p a value = false := by
    intro value
    simp [ordinaryNumber,absent]
  cases r <;> try contradiction
  case number load t =>
    cases eq : load[0]? <;> simp [independent,eq,off]
  case reversed q event t =>
    simp [independent,off,OrderedRead.valid]
    split <;> simp [absent]
  case orderTest q => exact off _

theorem used (ok : authorized args p a r) (only : independent args p a r = false) :
    ∃ l key, operand r = some l ∧ permit args p a l = some key := by
  cases r <;> try contradiction
  case number load t =>
    simp only [authorized,Id.run] at ok
    split at ok <;> try contradiction
    rename_i first read
    simp only [independent, read, Option.any_some] at only
    simp [numeric,only] at ok
    split at ok <;> try contradiction
    rename_i found
    obtain ⟨key,matching⟩ := Option.isSome_iff_exists.mp found
    exact ⟨first,key,read,matching⟩
  case reversed l event t =>
    cases receipt : permit args p a l with
    | some key => exact ⟨l,key,rfl,receipt⟩
    | none =>
      simp [independent,receipt] at only
      simp [authorized,numeric,receipt,only] at ok
  case orderTest q =>
    change ordinaryNumber args p a q.call = false at only
    simp only [authorized,OrderTest.valid,Bool.and_eq_true] at ok
    have h := ok.1.2
    simp [numeric,only] at h
    obtain ⟨key,matching⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q.call,key,rfl,matching⟩

-- The grant can be spent only on a common file and producer name.
-- Replacing this scoped permission with its unqualified counterpart
-- would have allowed that same numeric operand on either side.
structure Witness (args : List String) (p : Pool) (a b : Body) (r : Rule)
    (l : Label) (file name : String) : Prop where
  source : operand r = some l
  before : path p a = some file
  after : path p b = some file
  old : producer p a l = some name
  new : producer p b l = some name
  granted : term file name ∈ args
  permission : authorized args p a r
  receipt : permit args p a l = some (term file name)
  spelling : (term file name).splitOn ":" = ["file-number",file,name]
  wider : ∀ other, ordinaryNumber (("number:" ++ name) :: "numeric-predicates" :: other) p a l ∧
    ordinaryNumber (("number:" ++ name) :: "numeric-predicates" :: other) p b l

theorem selected {key : String} (ok : authorized args p a r) (pair : aligned args p a b r)
    (source : operand r = some l) (found : permit args p a l = some key) :
    ∃ file name, key = term file name ∧ Witness args p a b r l file name := by
  obtain ⟨file,name,atFile,called,rfl,allowed,parts⟩ := bound found
  simp [aligned,source,found] at pair
  have right := pair.2.symm.trans called
  exact ⟨file,name,rfl,source,atFile,pair.1.symm.trans atFile,called,right,allowed,ok,found,parts,
    fun _ => ⟨wide called,wide right⟩⟩

theorem checked (ok : authorized args p a r) (pair : aligned args p a b r)
    (only : independent args p a r = false) :
    ∃ l file name, Witness args p a b r l file name := by
  obtain ⟨l,key,source,found⟩ := used ok only
  obtain ⟨file,name,_,witness⟩ := selected ok pair source found
  exact ⟨l,file,name,witness⟩

end FileNumber

structure Edit where
  start : Nat
  rule : Rule

def labels (b : Body) := b.code.map Op.label

def fits (b : Body) (i : Nat) (xs : Array Label) : Bool :=
  decide ((labels b).extract i (i + xs.size) = xs)

-- The mixed check is a fallback for a whole-file comparison. Admit
-- only explicitly selected families. Operand declarations refine a family.
def modes (mode : Nat) (args : List String) : List Nat :=
  if mode != 4096 then [mode] else
    let aliases := if args.any (fun s => (Methods.parse s).isSome) then [131072] else []
    let globals := if Globals.enabled args then [Globals.mode] else []
    let orders := if !Exchange.enabled args then [] else
      if numericEnabled args then [Exchange.mode,OrderTest.mode] else [Exchange.mode]
    aliases ++ ([("exception-construction",64), ("numeric-predicates",128), ("string-concatenation",256),
     ("program-name-alias",512), ("hash-key-alias",1024), ("endless-slice",2048),
     ("array-index",Offsets.mode), ("literal-interpolation",Pieces.mode)].filterMap
      fun (name,flag) => if args.contains name || (flag == 128 && FileNumber.enabled args)
        then some flag else none) ++ globals ++ orders

-- Outside the window all instructions and addresses must agree. No
-- handler, dispatch table or jump may enter the middle of either side.
def validate (mode : Nat) (args : List String) (p : Pool) (a b : Body) (e : Edit) : Bool :=
  let i := e.start
  let r := e.rule
  decide (r.mode ∈ modes mode args) && authorized args p a r && fits a i r.old && fits b i r.new

-- The first differing instruction is the zero. The operand comes
-- from the final image. Validation compares both whole intervals,
-- including the direction of the old comparison and the new send.
def OrderTest.suggest (xs ys : Array Label) (j : Nat) : Option OrderTest := do
  guard ((← xs[j]?).opcode == "putobject_INT2FIX_0_")
  for k in [j+1:min ys.size (xs.size-1)] do
    let op ← xs[k+1]?
    let last ← ys[k]?
    if op.opcode == "send" && last.opcode == "send" then
      for test in [Test.zero,.positive,.negative] do
        if last = send test.pred 0 && op = send test.reverse.op 1 then
          return ⟨ys.extract j (k-1),← ys[k-1]?,test⟩
    if op ≠ last then break
  none

def searchOne (mode : Nat) (args : List String) (p : Pool) (a b : Body)
    (xs : Array Label) (j : Nat) : Option Edit := do
  let atSite := validate mode args p a b
  if mode == OrderTest.mode then
    let q ← OrderTest.suggest xs (labels b) j
    let e := Edit.mk j (.orderTest q)
    if atSite e then return e
    none
  match mode with
  | 64 =>
    let op ← xs[j]?
    for n in [0,1] do
      if op = send "new" n then
        for i in [j-96:j] do
          if xs[i]?.any (·.opcode == "putself") then
            let e := Edit.mk i (.exception (xs.extract i j) n)
            if atSite e then return e
  | 128 =>
    for test in [Test.zero,.positive,.negative] do
      if let some z := xs[j]? then
        if let some load := xs[j+1]? then
          let rev := Edit.mk j (.reversed load z.event test)
          if atSite rev then return rev
      for n in [1,3] do
        let e := Edit.mk (j-n) (.number (xs.extract (j-n) j) test)
        if atSite e then return e
  | 256 =>
    for k in [j:min xs.size (j+96)] do
      unless xs[k]? = some (send "+" 1) do continue
      let tail := if xs[k+2]? = some (send "+" 1) then xs[k+1]? else none
      for i in [k-96:k] do
        let lit ← xs[i]?
        if (utf8 p lit).isSome then
          for w in [tail,none] do
            let e := Edit.mk i (.leading lit (xs.extract (i+1) k) w)
            if atSite e then return e
      let lit ← xs[k-1]?
      if (utf8 p lit).isSome then
        for w in [tail,none] do
          let e := Edit.mk j (.trailing (xs.extract j (k-1)) lit w)
          if atSite e then return e
  | 33554432 =>
    let (i,q) ← Pieces.suggest args p xs (labels b) j
    let e := Edit.mk i (.interpolation q)
    if atSite e then return e
  | 16777216 =>
    let (i,q) ← Offsets.suggest p a b j
    let e := Edit.mk i (.offset q)
    if atSite e then return e
  | 8388608 =>
    let ys := labels b
    for back in [false,true] do
      if let some q := Exchange.suggest p xs ys j back then
        let e := Edit.mk j (.exchange q)
        if atSite e then return e
  | 131072 =>
    let (start,call) ← Methods.suggest p a b j
    let e := Edit.mk start (.aliasRead (.method call) false)
    if atSite e then return e
  | 512 | 4194304 =>
    let q ← Globals.suggest a b j (mode == 512)
    let e := Edit.mk j (.aliasRead (.globalRead q) false)
    if atSite e then return e
  | 1024 =>
    for back in [false,true] do
      let e := Edit.mk j (.aliasRead .hashKey back)
      if atSite e then return e
  | 2048 =>
    let op ← xs[j]?
    if let [.word i] := op.operands then
      let e := Edit.mk j (.slice (.literal i op.event))
      if atSite e then return e
    let e := Edit.mk (j-1) (.slice (.dynamic (← xs[j-1]?)))
    if atSite e then return e
  | _ => none
  none

def firstDiff (a b : Body) : Nat :=
  ((labels a).zip (labels b)).findIdx (fun (x,y) => decide (x ≠ y))

def search (mode : Nat) (args : List String) (p : Pool) (a b : Body) : Option Edit :=
  let xs := labels a
  let j := firstDiff a b
  (modes mode args).findSome? fun m => searchOne m args p a b xs j

-- A body may use only the largest temporary stack change justified
-- by a site actually checked in that body. Other enabled laws add none.
def Rule.slack (r : Rule) : Nat := match r with
  | .interpolation q => q.slack
  | .offset q => 1 + q.start.before.size
  | .exchange q => q.changes.length
  | .leading .. | .trailing .. => 3
  | .aliasRead .. | .slice .. => 0
  | _ => 1

-- Only these expressions consume nothing below entry and push one
-- result. They can be an argument of a surrounding checked expression.
-- A marker can never establish a named operand or an inferred type.
def Rule.mark : Rule → Marker
  | .aliasRead (.method q) _ => if q.guarded then .guarded else .site
  | .leading .. | .trailing .. | .exchange .. | .offset .. | .interpolation .. => .value
  | _ => .site

def Edit.left (e : Edit) (a : Body) : Option Body := do
  let b ← collapse a e.start (e.start + e.rule.old.size) e.rule.mark
  match e.rule with
  | .offset q => q.receiver.base.release 1 b
  | _ => return b

-- The same proof of a guarded region is usable on its own or
-- alongside other families. Recheck the selected kind in the plan.
def Guard.allowed (m kind : Nat) :=
  m == 4096 || (m == Fallthrough.mode && kind == 32) || (m == conversionMode && kind == 16)

inductive Corresponds (mode : Nat) (args : List String) (p : Pool) : Nat → Body → Body → Prop where
  | last {slack a b} : equivalent a b slack → Corresponds mode args p slack a b
  | site {slack a b x y e} : validate mode args p a b e →
    e.left a = some x →
    collapse b e.start (e.start + e.rule.new.size) e.rule.mark = some y →
    Corresponds mode args p (max slack e.rule.slack) x y → Corresponds mode args p slack a b

  | identity {slack a b x y} (e : Identity.Edit) : e.check mode args p a b →
    e.left a = some x → e.right b = some y →
    Corresponds mode args p (max slack 1) x y → Corresponds mode args p slack a b
  | skip {slack a b x y} (e : Fallthrough.Edit) : e.check mode args p a b →
    e.left a = some x → e.right b = some y →
    Corresponds mode args p (max slack 1) x y → Corresponds mode args p slack a b
  | terminal {slack a b x y} (e : ReturnArm.Edit) : e.check a b →
    e.left a = some x → e.right b = some y →
    Corresponds mode args p slack x y → Corresponds mode args p slack a b
  | read {slack a b x y} (e : Reads.Edit) : e.check mode args p a b →
    e.left a = some x → e.right b = some y →
    Corresponds mode args p (max slack e.change.slack) x y → Corresponds mode args p slack a b
  | observed {slack a b x y} (e : Predicate.SiteAt) : e.check mode args p a b →
    collapse a e.start (e.start + e.old.length) e.change.consumer.mark = some x →
    collapse b e.start (e.start + e.new.length) e.change.consumer.mark = some y →
    Corresponds mode args p (max slack 1) x y → Corresponds mode args p slack a b

  | guarded {slack a b x y r kind} : Guard.allowed mode kind → Guard.Evidence args p a b r kind →
    collapse a r.start r.left .guarded = some x →
    collapse b r.start r.right .guarded = some y →
    Corresponds mode args p (max slack 1) x y → Corresponds mode args p slack a b

-- Search positions refer to the successively collapsed arrays. These
-- are hints only. The whole-body checker rechecks the original words.
inductive Hint where
  | edit (e : Edit)
  | identity (e : Identity.Edit)
  | skip (e : Fallthrough.Edit)
  | terminal (e : ReturnArm.Edit)
  | read (e : Reads.Edit)
  | observed (e : Predicate.SiteAt)
  | guarded (region : Guard.Region) (kind : Nat)

def Hint.mode : Hint → Nat
  | .edit e => e.rule.mode
  | .identity _ => Identity.mode
  | .skip e => e.change.used
  | .terminal _ => 0
  | .read _ => Reads.mode
  | .observed e => e.change.used
  | .guarded _ k => k

-- One consumed branch may use both the replay rule and several
-- predicate operators. Count every family in the combined-mode check.
def Hint.families : Hint → Nat
  | .read e => e.change.filters.foldl (fun mask u => mask ||| u.flag) Reads.mode
  | h => h.mode

structure Certificate (P : Prop) where
  used : Nat
  hints : List Hint
  proof : P

private structure Step (mode : Nat) (args : List String) (p : Pool)
    (slack : Nat) (a b : Body) where
  hint : Hint
  next : Nat
  left : Body
  right : Body
  extend : Corresponds mode args p next left right → Corresponds mode args p slack a b

private def consumed : Hint → Bool
  | .read e => e.change.consumed
  | _ => false

private def advance (mode : Nat) (args : List String) (p : Pool) (allowTail : Bool)
    (slack : Nat) (a b : Body) : Option (Step mode args p slack a b) := do
  let some e := search mode args p a b | do
    if mode == Identity.mode || mode == 4096 && Identity.enabled args then
      if let some e := Identity.search args p a b (firstDiff a b) then
        if ok : e.check mode args p a b then
          match h : e.left a, k : e.right b with
          | some x, some y => return ⟨.identity e,max slack 1,x,y,.identity e ok h k⟩
          | _,_ => none
    if mode == Reads.mode || mode == 4096 then
      if let some e := Reads.discover mode args p a b (firstDiff a b) then
        if ok : e.check mode args p a b then
          match h : e.left a, k : e.right b with
          | some x, some y => return ⟨.read e,max slack e.change.slack,x,y,.read e ok h k⟩
          | _,_ => none
      if allowTail then
        if let some e := ReturnArm.search a (firstDiff a b) then
          if ok : e.check a b then
            match h : e.left a, k : e.right b with
            | some x, some y => return ⟨.terminal e,slack,x,y,.terminal e ok h k⟩
            | _,_ => none
    if mode == Fallthrough.mode || mode == Guard.conversionMode || mode == 4096 then
      if let some e := Fallthrough.search mode args p a b (firstDiff a b) then
        if ok : e.check mode args p a b then
          match h : e.left a, k : e.right b with
          | some x, some y => return ⟨.skip e,max slack 1,x,y,.skip e ok h k⟩
          | _,_ => none
    if let some t := Predicate.search mode args p a b (firstDiff a b) then
      if ok : t.check mode args p a b then
        match h : collapse a t.start (t.start+t.old.length) t.change.consumer.mark,
              k : collapse b t.start (t.start+t.new.length) t.change.consumer.mark with
        | some x, some y => return ⟨.observed t,max slack 1,x,y,.observed t ok h k⟩
        | _, _ => none
    guard (Guard.allowed mode 32 || Guard.allowed mode 16)
    let r ← Guard.locate a (firstDiff a b)
    let ⟨kind,proof⟩ ← Guard.prove args p a b r
    if auth : Guard.allowed mode kind then
      match h : collapse a r.start r.left .guarded, k : collapse b r.start r.right .guarded with
      | some x, some y =>
        return ⟨.guarded r kind,max slack 1,x,y,.guarded auth proof h k⟩
      | _, _ => none
    else none
  if ok : validate mode args p a b e then
    match h : e.left a,
          k : collapse b e.start (e.start + e.rule.new.size) e.rule.mark with
    | some x, some y =>
      return ⟨.edit e,max slack e.rule.slack,x,y,.site ok h k⟩
    | _, _ => none
  else none

-- A CFG search can ask for a single proposed edit starting from a
-- pair of suffixes. This is only a hint. The body checker re-reads
-- every affected operation at its physical PC in the full inputs.
def firstHint (args : List String) (p : Pool) (a b : Body) : Option Hint :=
  (advance 4096 args p false 0 a b).map (·.hint)

-- Each step consumes original instructions. Use the size of the input
-- as the search budget. Accumulate the proof as an erased continuation
-- so a long sequence of edits does not retain all intermediate bodies.
private def collect (mode : Nat) (args : List String) (p : Pool) (tails : Bool) {P : Prop} :
    Nat → Nat → List Hint → (slack : Nat) → (a b : Body) →
    (Corresponds mode args p slack a b → P) → Option (Certificate P)
  | 0, _, _, _, _, _, _ => none
  | fuel+1, used, hints, slack, a, b, extend =>
    if done : equivalent a b slack then some ⟨used,hints.reverse,extend (.last done)⟩
    else match advance mode args p (tails || hints.any consumed) slack a b with
      | none => none
      | some s => collect mode args p tails fuel (used ||| s.hint.families) (s.hint :: hints)
          s.next s.left s.right (fun h => extend (s.extend h))

def certify (mode : Nat) (args : List String) (p : Pool) (a b : Body) :
    Option (Certificate (Corresponds mode args p 0 a b)) :=
  collect mode args p false (a.code.size+b.code.size+1) 0 [] 0 a b id

-- Only the mixed file checker requests these extra hints. It must
-- prove isolation and match the exact suffix at the original PCs.
def certifyWithTails (args : List String) (p : Pool) (a b : Body) :
    Option (Certificate (Corresponds 4096 args p 0 a b)) :=
  collect 4096 args p true (a.code.size+b.code.size+1) 0 [] 0 a b id

-- Destination changes count only as a reason to start the search.
-- A claimed unreachable edge is rechecked against its actual producer.
def differs (a b : Body) : Bool :=
  decide (labels a ≠ labels b) || a.code.map Op.dest != b.code.map Op.dest

def Related (mode : Nat) (args : List String) (p : Pool) (a b : Body) :=
  a = b ∨ (differs a b ∧ Corresponds mode args p 0 a b)

def Evidence (mode : Nat) (args : List String) (a b : Image) : Prop :=
  a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies ∧
    ∀ i : Fin a.bodies.size, ∃ x y, a.bodies[i.val]? = some x ∧ b.bodies[i.val]? = some y ∧
      Related mode args a.pool x y

def pair (mode : Nat) (args : List String) (p : Pool) (x y : Body) :
    Option (Certificate (Related mode args p x y)) := do
  if eq : x = y then return ⟨0,[],.inl eq⟩
  if diff : differs x y then
    let proof ← certify mode args p x y
    return ⟨proof.used,proof.hints,.inr ⟨diff,proof.proof⟩⟩
  else none

def result (mode : Nat) (args : List String) (a b : Image) (i : Fin a.bodies.size) : Option Nat := do
  let x ← a.bodies[i.val]?
  let y ← b.bodies[i.val]?
  return (← pair mode args a.pool x y).used

-- An unrelated opt-in must not widen the single-family check.
def familiesOK (m : Nat) (a b : Image) (rows : List (Option Nat)) : Bool :=
  let mask := rows.foldl (fun n x => n ||| x.getD 0) 0
  -- Apply this veto to proofs which actually rely on a conversion
  -- contract. Supplying an unused law must not disable another proof.
  (m != 4096 || mask &&& (mask-1) != 0) &&
    (mask &&& (16 ||| Identity.mode ||| Offsets.mode ||| Pieces.mode) == 0 || !(a.invokes "using" || b.invokes "using"))

def check (mode : Nat) (args : List String) (a b : Image) : Bool :=
  decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies) &&
    (let rows := (List.finRange a.bodies.size).map (result mode args a b)
     rows.all Option.isSome && familiesOK mode a b rows)

theorem evidence {m args a b} (ok : check m args a b) : Evidence m args a b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,Function.comp_apply] at ok
  refine ⟨ok.1.1,ok.1.2.1,ok.1.2.2,?_⟩
  intro i
  have hi : i ∈ List.finRange a.bodies.size := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val, by simp, by simp⟩
  have found := ok.2.1 i hi
  unfold result at found
  cases hx : a.bodies[i.val]? <;> cases hy : b.bodies[i.val]? <;>
    rw [hx,hy] at found <;> try contradiction
  rename_i x y
  cases h : pair m args a.pool x y with
  | none => simp [h] at found
  | some cert => exact ⟨x,y,rfl,rfl,cert.proof⟩

def read (x : IBF.Input) : Except String (Option Image) := do return image (← IBF.decode x)

def readFor (args : List String) (x : IBF.Input) : Except String (Option Image) := do
  let raw ← IBF.decode x
  return (Offsets.project args raw).bind (Caches.project args)

theorem readFor_recover {args : List String} {x : IBF.Input} {v : Image}
    (ok : readFor args x = .ok (some v)) :
    ∃ raw, IBF.decode x = .ok raw ∧ Offsets.project args raw = some (Caches.recover args v) := by
  cases h : IBF.decode x <;> simp [readFor,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i raw
  refine ⟨raw,rfl,?_⟩
  obtain ⟨a,source,check⟩ := Option.bind_eq_some_iff.mp ok
  rw [Caches.lossless check]
  exact source

def readPair (args : List String) (left right : IBF.Input) : Except String (Option (Image × Image)) := do
  if Catalog.enabled args then
    let x ← IBF.decode left
    let y ← IBF.decode right
    let layout := Catalog.plan args x y
    return (do
      let a ← Catalog.project layout x >>= Caches.project args
      let b ← Catalog.project layout y >>= Caches.project args
      return (a,b))
  let some a ← readFor args left | return none
  let some b ← readFor args right | return none
  return some (a,b)

theorem readPair_recover {args : List String} {left right : IBF.Input} {a b : Image}
    (useCatalog : Catalog.enabled args)
    (ok : readPair args left right = .ok (some (a,b))) :
    ∃ x y, IBF.decode left = .ok x ∧ IBF.decode right = .ok y ∧
      Catalog.Faithful x (Caches.recover args a) ∧
      Catalog.Faithful y (Caches.recover args b) := by
  cases hx : IBF.decode left <;>
    simp [readPair,useCatalog,hx,bind,Except.bind,pure,Except.pure] at ok
  rename_i x
  cases hy : IBF.decode right <;> simp [hy] at ok
  rename_i y
  refine ⟨x,y,rfl,rfl,?_⟩
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨⟨u,hx',ca⟩,v,hy',cb⟩ := ok
  rw [Caches.lossless ca,Caches.lossless cb]
  exact ⟨Catalog.checked hx',Catalog.checked hy'⟩

def verify (mode : Nat) (args : List String) (left right : IBF.Input) : Except String (Option Nat) := do
  let some (a,b) ← readPair args left right | return none
  if check mode args a b then
    return some ((a.bodies.zip b.bodies).filter (fun (x,y) => decide (x ≠ y))).size
  return none

theorem binary {mode : Nat} {args : List String} {left right : IBF.Input} {n : Nat}
    (ok : verify mode args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ Evidence mode args a b := by
  cases hl : readPair args left right <;> simp [verify,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i v
  cases v <;> simp at ok
  rename_i pair
  obtain ⟨a,b⟩ := pair
  by_cases h : check mode args a b
  · exact ⟨a,b,rfl,evidence h⟩
  · simp [h] at ok

end Site
