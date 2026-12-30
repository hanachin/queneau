import BodyRangeInputs
import HoistInputs
import BodyDelivery
import BodyExceptions
import BodyDuplicate
import BodyTrailing
import BodyExchange
import BodyOffsetInputs
import BodyPieces
import BodyArithmetic

/-! Instantiate the entry checker with separately proved analyses.
    One body may contain all of them, including nested expressions. -/
namespace Site.Exec.Stack.Context
open Flow Flow.Machine Origin

def exceptions : Scheme Exceptions.Location where
  inspect args a _ i pc
    | .law _ (.exception load argc) _ _ =>
      Exceptions.identify args a.pool (atIndex a i) (fun _ => true) pc load argc
    | _ => none
  requires args a host _ _ i _ := Nonempty (Exceptions.Registry args a host i)
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · obtain ⟨registry⟩ := req
      rw [← calls i] at ok
      exact Exceptions.established init seen registry ok log
    · contradiction

inductive Input where
  | slot (n : Nat) (source : Binding.Requirement)
  | operation (op : Label)
  deriving DecidableEq

def Input.Holds {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (property : Value → Prop) : Input → Prop
  | .slot n r => Binding.Holds a host s x i n property r
  | .operation l => Binding.Output a.pool (host.vm i) property l

def producerInput (a : Image) (root i pc : Nat) : Operands.Producer → Option Input
  | .slot n => (Binding.inspect a root i n pc false).map (Input.slot n)
  | .operation op => some (.operation op)

structure TextInput where
  value : Input
  tail : Option Label
  copy : Option (Label × Array Label)
  deriving DecidableEq

def textHolds {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (d : Text.Strings H) : Input → Prop
  | .slot n r => Binding.Holds a host s x i n (Strings.Ordinary d) r
  | .operation op => Operands.Produces a.pool (host.vm i) op (Strings.Readable d)

def copyHolds {H : Type} (p : Pool) (vm : Runtime H) (d : Text.Strings H) :
    Option (Label × Array Label) → Prop
  | none => True
  | some (l,xs) => Duplicate.Private d p vm l ∧ ∀ cmd ∈ xs.toList, Hidden.Independent p vm cmd

def strings : Scheme TextInput where
  inspect _ a root i pc
    | .law _ (.leading l xs w) _ _ => do
      let src ← (if l.opcode = "dupstring" then Duplicate.inspect a.pool l xs w
                else Strings.inspect a.pool l xs w)
      return ⟨← producerInput a root i pc src,w,if l.opcode = "dupstring" then some (l,xs) else none⟩
    | _ => none
  requires _ a host s x i r :=
    ∃ d, Strings.Standard d a.pool (host.vm i) ∧ Text.Finish d a.pool (host.vm i) r.tail ∧
      textHolds a host s x i d r.value ∧ copyHolds a.pool (host.vm i) d r.copy
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · simp [Option.bind_eq_some_iff] at ok
      obtain ⟨src,valid,v,supplied,rfl⟩ := ok
      obtain ⟨d,ops,finish,typed,extra⟩ := req
      have source : Strings.Supplies d a.pool (host.vm i) t src := by
        cases src with
        | slot n =>
          obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp supplied
          exact Binding.resolved found init seen calls typed
        | operation l =>
          cases supplied
          exact typed
      split at valid
      · rename_i dup
        simp only [dup,if_true,copyHolds] at extra
        exact Duplicate.established ops finish valid source extra.1 extra.2 log
      · exact Strings.established ops finish valid source log
    · contradiction

structure Suffix where
  value : Input
  expression : Array Label
  literal : Label
  following : Option (Nat × Binding.Requirement)
  deriving DecidableEq

def laterInput (a : Image) (root i pc : Nat) (xs : Array Label) (w : Option Label) :
    Option (Option (Nat × Binding.Requirement)) := do
  let some n ← Trailing.last xs w | return none
  return some (n,← Binding.inspect a root i n pc true)

def laterHolds {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat) (d : Text.Strings H) :
    Option (Nat × Binding.Requirement) → Prop
  | none => True
  | some (n,r) => Text.Temporary d ∧ Local.Private a host i n ∧ Binding.Holds a host s x i n (Strings.Ordinary d) r

private theorem later {a : Image} {host : Host H} {s t : State H} {d : Text.Strings H}
    {root i pc x : Nat} {xs : Array Label} {w : Option Label}
    {r : Option (Nat × Binding.Requirement)}
    (cert : laterInput a root i pc xs w = some r)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (typed : laterHolds a host s x i d r)
    (u : State H) (run : Operands.Evaluation a.pool (host.vm i) (Moved.empty t) xs.toList.reverse u) :
    Trailing.Later d {u with stack := t.stack} w := by
  unfold laterInput Trailing.last at cert
  split at cert
  · trivial
  · rename_i e n
    split at cert
    · rename_i safe
      simp [Option.bind_eq_some_iff] at cert
      obtain ⟨source,found,rfl⟩ := cert
      obtain ⟨temporary,privacy,holds⟩ := typed
      obtain ⟨v,get,ok⟩ := Binding.resolved found init seen calls holds
      have stable := Moved.kept privacy
        (fun l h => List.all_eq_true.mp safe l (List.mem_reverse.mp h)) run
      exact ⟨n,e,rfl,⟨v,stable.trans get,ok⟩,temporary⟩
    · contradiction
  · contradiction

def trailing : Scheme Suffix where
  inspect _ a root i pc
    | .law _ (.trailing xs l w) _ _ => do
      let src ← Trailing.check a.pool xs l
      return ⟨← producerInput a root i pc src,xs,l,← laterInput a root i pc xs w⟩
    | _ => none
  requires _ a host s x i r :=
    ∃ d, Strings.Standard d a.pool (host.vm i) ∧ Moved.Allowed a.pool (host.vm i) r.expression ∧
      Text.SuffixCopy d a.pool (host.vm i) r.literal ∧ textHolds a host s x i d r.value ∧
      laterHolds a host s x i d r.following
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · simp [Option.bind_eq_some_iff] at ok
      obtain ⟨src,valid,v,supplied,w,last,rfl⟩ := ok
      obtain ⟨d,standard,ops,cp,typed,after⟩ := req
      apply Trailing.established standard valid _ cp ops (later last init seen calls after) log
      cases src with
      | slot n =>
        obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp supplied
        exact Binding.resolved found init seen calls typed
      | operation => cases supplied; exact typed
    · contradiction

structure IntegerInput where
  value : Input
  change : Exchange.Change
  earlier : Array Label
  deriving DecidableEq

def integerSource (a : Image) (root i pc : Nat) (w : Substitution Exchange.Change) :
    Option (List IntegerInput) := do
  let src ← Integers.inspect a.pool w.change
  let safe : Bool := match src with
    | .slot n => w.front.toList.all (Local.unwritten n)
    | .operation _ => true
  guard safe
  return [⟨← producerInput a root i pc src,w.change,w.front⟩]

-- Moving an operand across another expression also requires the same
-- value after that expression. Ordinary propagation to a read requires
-- only its declared property, which can survive reassignment.
def Input.fixed {H : Type} (a : Image) (host : Host H) (i : Nat) : Input → Prop
  | .slot n _ => Local.Private a host i n
  | .operation _ => True

def IntegerInput.Holds {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (r : IntegerInput) :=
  Moved.Allowed a.pool (host.vm i) r.change.expression ∧
    r.value.fixed a host i ∧ r.value.Holds a host s x i Integers.integer

-- Each inner expression sees the state left by the unchanged prefix
-- of *its own* substitution. A prefix that stopped needs no operand.
private theorem integerStep {a : Image} {host : Host H} {s t : State H}
    {root i pc x : Nat} {w : Substitution Exchange.Change} {inputs : List IntegerInput}
    (cert : integerSource a root i pc w = some inputs)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (size : Operands.Primitives a.pool (host.vm i))
    (ops : Integers.comparisons a.pool (host.vm i))
    (req : ∀ r ∈ inputs, r.Holds a host s x i) (log : History) :
    ExchangeReady (scalar a.pool (host.vm i)) w.change
      (Site.run (scalar a.pool (host.vm i)) w.front (.live t log)) := by
  cases out : Site.run (scalar a.pool (host.vm i)) w.front (.live t log) with
  | stop e h =>
    have done (xs : Array Label) : Site.run (scalar a.pool (host.vm i)) xs (.stop e h) = .stop e h := by
      unfold Site.run
      rw [← Array.foldl_toList]
      exact stopped _ _ _ _ _
    exact .stop (.stop e h) (done _) (done _) (fun _ => rfl)
  | live u h =>
    have prefixDone : Operands.Evaluation a.pool (host.vm i) t w.front.toList.reverse u := by
      apply Operands.evaluated (log := log) (hist := h)
      rw [List.reverse_reverse]
      simpa [Site.run,along] using out
    simp [integerSource,guard,Option.bind_eq_some_iff] at cert
    obtain ⟨src,valid,safe,v,supplied,rfl⟩ := cert
    obtain ⟨stack,privacy,typed⟩ := req _ List.mem_cons_self
    apply Integers.established size ops stack valid _ h
    cases src with
    | slot n =>
      obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp supplied
      obtain ⟨z,get,ok⟩ := Binding.resolved found init seen calls typed
      have safe' : w.front.toList.all (Local.unwritten n) := by simpa using safe
      have keep := Moved.kept privacy
        (fun l mem => List.all_eq_true.mp safe' l (List.mem_reverse.mp mem)) prefixDone
      exact ⟨z,keep.trans get,ok⟩
    | operation l =>
      cases supplied
      intro s k t step v rest top
      obtain ⟨u,us,eq,h⟩ := typed s k t step
      rw [top] at eq
      exact (List.cons.inj eq).1.symm ▸ h

def integers : Scheme (List IntegerInput) where
  inspect _ a root i pc
    | .law _ (.exchange g) _ _ => do
      guard (Series.links Exchange.Change.emit g.before g.after g.changes)
      collect (integerSource a root i pc) g.changes
    | _ => none
  requires _ a host s x i inputs :=
    Operands.Primitives a.pool (host.vm i) ∧ Integers.comparisons a.pool (host.vm i) ∧
      ∀ r ∈ inputs, r.Holds a host s x i
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · simp [guard,Option.bind_eq_some_iff] at ok
      refine ⟨ok.1,fun w mem => ?_⟩
      obtain ⟨inputs,found,sub⟩ := contained ok.2 mem
      exact integerStep found init seen calls req.1 req.2.1
        (fun item h => req.2.2 item (sub item h)) log
    · contradiction

-- The same four obligations as a single exchange on a send, plus
-- the usual numeric protocol on integers. Its type follows from the
-- exchange, so there is no independent premise about a second result.
def orderTests : Scheme OrderTest where
  inspect args a _ i _
    | .law _ (.orderTest q) _ _ =>
      if authorized args a.pool (atIndex a i) (.orderTest q) then some q else none
    | _ => none
  requires _ a host _ _ i q :=
    Operands.Primitives a.pool (host.vm i) ∧ Integers.comparisons a.pool (host.vm i) ∧
    Moved.Allowed a.pool (host.vm i) q.expression ∧
    Binding.Output a.pool (host.vm i) Integers.integer q.call ∧
    Source.Standard a.pool (host.vm i) Arithmetic.integers false q.test
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · split at ok
      · rename_i checked
        cases ok
        obtain ⟨size,ops,allowed,given,ordinary⟩ := req
        apply Integers.orderTest size ops allowed (Integers.producer_checked checked) _
          (fun n => ordinary (.integer n) trivial) t log
        intro u k v step z rest stack
        obtain ⟨w,ws,eq,h⟩ := given u k v step
        rw [stack] at eq
        exact (List.cons.inj eq).1.symm ▸ h
      · contradiction
    · contradiction

structure NumberInput where
  value : Input
  reversed : Bool
  test : Test
  deriving DecidableEq

def numeric (a : Image) (root i pc : Nat) : Source.Requirement → Option NumberInput
  | .number x ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ t => do
    return ⟨.slot n (← Binding.inspect a root i n x true),false,t⟩
  | .number _ l t =>
    if Binding.external l then some ⟨.operation l,false,t⟩ else none
  | .reversed n t => do
    return ⟨.slot n (← Binding.inspect a root i n pc true),true,t⟩
  | _ => none

def numberHolds {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat) (r : NumberInput) :=
  ∃ domain, Source.Standard a.pool (host.vm i) domain r.reversed r.test ∧
    r.value.Holds a host s x i (Source.IsNumber domain)

private theorem operation {a : Image} {H : Type} {host : Host H} {i : Nat}
    {domain : Nat → Prop} {l : Label} (external : Binding.external l)
    (gives : Binding.Output a.pool (host.vm i) (Source.IsNumber domain) l)
    (initial : Process H) (pc : Nat) : Source.Read a host initial i pc domain l := by
  unfold Source.Read
  split
  · simp [Binding.external,Facts.creates] at external
  · trivial
  · trivial
  · exact fun s _ _ => gives s

def numbers : Scheme NumberInput where
  inspect _ a root i pc part :=
    numeric a root i pc (Source.infer (atIndex a i) (fun _ => true) pc part)
  requires _ a host s x i := numberHolds a host s x i
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    obtain ⟨domain,ops,typed⟩ := req
    apply Source.infer_sound (domain := domain) init seen _ log
    rw [calls i]
    unfold numeric at ok
    split at ok
    · rename_i y _ n test src
      rw [src]
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨_,cert,rfl⟩ := ok
      exact ⟨fun _ visit => Binding.resolved cert init visit calls typed,ops⟩
    · split at ok
      · cases ok
        rename_i _ _ _ _ src external
        rw [src]
        exact ⟨operation external typed _ _,ops⟩
      · contradiction
    · rename_i n test src
      rw [src]
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨_,cert,rfl⟩ := ok
      exact ⟨fun _ visit => Binding.resolved cert init visit calls typed,ops⟩
    · contradiction

def Contract {H : Type} (a : Image) (host : Host H) (i : Nat) :
    Option Contracts.Need → Prop
  | some c =>
    Facts.Allocations a.pool (host.vm i) ∧
    Binding.Output a.pool (host.vm i) c.result.info.ok c.label
  | none => ∃ exact, StringConversion.Identity a.pool (host.vm i) exact

def guards : Scheme (Option Contracts.Need) where
  inspect args a _ _ _
    | .guard _ g h _ _ => (Guard.proveGraphs args a.pool g h).map (·.need)
    | _ => none
  requires _ a host _ _ i r := Contract a host i r
  sound := by
    intro H args a root i pc part r host s t x ok _ _ _ req log
    split at ok
    · obtain ⟨q,cert,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [Need,Region.pre,cert]
      cases h : q.need with
      | none =>
        rw [h] at req
        exact req
      | some c =>
        rw [h] at req
        exact ⟨req.1,fun u v _ normal => req.2 u 0 v normal⟩
    · contradiction

def values := exceptions.orElse (strings.orElse (numbers.orElse guards))

def predicates : Scheme Predicate.Change where
  inspect _ _ _ _ _
    | .observed c _ _ => some c
    | _ => none
  requires _ a host _ _ i c := Pred.Requires a.pool (host.vm i) c
  sound := by
    intro H args a root i pc part r host s t x ok _ _ _ req log
    split at ok
    · cases ok
      exact req
    · contradiction

inductive ReadInput where
  | again (q : Answer.Rebuild)
  | decision (d : Decision.Cut)
  | decisionSlot (d : Decision.Cut) (q : Reads.Change) (slot : Nat) (source : Binding.Variable)
  | hoist (cut : Hoist.Cut) (slots : List Suspended)
  | operation (q : Reads.Change)
  | variable (q : Reads.Change) (slot : Nat) (source : Binding.Variable)

def reads : Scheme ReadInput where
  inspect _ a root i pc
    | .pick q .. => some (.again q)
    | .decision d .. => match d.readSlot with
      | none => some (.decision d)
      | some (q,n) => (Binding.variableAt a root i n pc).map (ReadInput.decisionSlot d q n)
    | .hoist cut =>
      (collect (Suspended.inspect a root i pc) cut.read.key.slots).map (ReadInput.hoist cut)
    | .read c .. => match Replay.contextSlot c with
      | none => some (.operation c)
      | some n => (Binding.variableAt a root i n pc).map (ReadInput.variable c n)
    | _ => none
  requires args a host s x i
    | .again q => q.Premise args a.pool (atIndex a i) (host.vm i)
    | .decision d => d.rules a.pool (host.vm i)
    | .decisionSlot d q n f => d.rules a.pool (host.vm i) ∧
      f.Holds a host s x i n (Replay.Accept (Replay.contextPost q))
    | .hoist cut rs => cut.Rules a.pool (host.vm i) ∧ cut.read.key.Initial a.pool (host.vm i) ∧
      ∀ item ∈ rs, item.requires a host s x i
    | .operation q => Replay.Rules a.pool (host.vm i) q
    | .variable q n f => Replay.Rules a.pool (host.vm i) q ∧
      f.Holds a host s x i n (Replay.Accept (Replay.contextPost q))
  sound := by
    intro H args a root i pc part r host s t x ok init seen calls req log
    split at ok
    · cases ok
      exact Answer.Rebuild.sound req
    · split at ok
      · rename_i absent
        cases ok
        refine ⟨req,?_⟩
        intro q n slot
        rw [absent] at slot
        contradiction
      · rename_i q n selected
        obtain ⟨f,known,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨rules,input⟩ := req
        obtain ⟨v,read,holds⟩ := Binding.variable_value known init seen calls input
        refine ⟨rules,?_⟩
        intro other index slot
        rw [selected] at slot
        cases slot
        intro w eq
        rw [read] at eq
        cases eq
        exact holds
    · obtain ⟨rs,known,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rules,initial,claims⟩ := req
      exact ⟨rules,Hoist.Source.initialized initial
        (Suspended.available known init seen calls claims)⟩
    · split at ok
      · rename_i absent
        cases ok
        refine ⟨req,?_⟩
        intro n h
        rw [absent] at h
        contradiction
      · rename_i n selected
        obtain ⟨f,known,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨rules,input⟩ := req
        obtain ⟨v,read,notFalse⟩ := Binding.variable_value known init seen calls input
        refine ⟨rules,?_⟩
        intro index h
        rw [selected] at h
        cases h
        intro w eq
        rw [read] at eq
        cases eq
        exact notFalse
    · contradiction

def skipped : Scheme Fallthrough.Change where
  inspect _ _ _ _ _
    | .skip c _ _ => some c
    | _ => none
  requires _ a host _ _ i c := Skip.need a.pool (host.vm i) c
  sound := by
    intro H args a root i pc part r host s t x ok _ _ _ req log
    split at ok
    · cases ok
      exact req
    · contradiction

def other := predicates.orElse (Ranges.scheme.orElse (Aliases.scheme.orElse values))

def identities := Delivery.scheme

def ordinary := skipped.orElse (reads.orElse other)
def previous := Indexing.scheme.orElse (integers.orElse (trailing.orElse (identities.orElse ordinary)))

def all := orderTests.orElse (Interpolation.scheme.orElse previous)

-- The combined contract is exactly the intersection of the two
-- contracts for the same send. The return type can be specialized
-- to integers because the first contract already requires them.
theorem orderTests_requires {H : Type} (args : List String) (a : Image) (host : Host H)
    (s : State H) (x i : Nat) (q : OrderTest) :
    orderTests.requires args a host s x i q ↔
      integers.requires args a host s x i [⟨.operation q.call,q.exchange,#[]⟩] ∧
      numbers.requires args a host s x i ⟨.operation q.call,false,q.test⟩ := by
  constructor
  · rintro ⟨size,ops,moved,returns,standard⟩
    refine ⟨⟨size,ops,?_⟩,Arithmetic.integers,standard,?_⟩
    · intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨moved,True.intro,returns⟩
    · intro state k next step
      obtain ⟨v,rest,top,typed⟩ := returns state k next step
      exact ⟨v,rest,top,by cases v <;> trivial⟩
  · rintro ⟨⟨size,ops,input⟩,domain,standard,_⟩
    obtain ⟨moved,_,returns⟩ := input _ List.mem_cons_self
    refine ⟨size,ops,moved,returns,?_⟩
    intro v typed
    cases v <;> try contradiction
    exact standard _ trivial

-- The named order test already checks the comparison against zero.
-- Use its dispatch and only the ordinary, non-reversed numeric law.
theorem orderedRead_standard {args : List String} {p : Pool} {b : Body} {l : Label}
    {event : Nat} {t : Test} (ok : OrderedRead.valid args p b l event t)
    {H : Type} {vm : Runtime H} (ops : Integers.comparisons p vm)
    (ordinary : Source.Standard p vm Arithmetic.integers false t.reverse) :
    Source.Standard p vm Arithmetic.integers true t := by
  let q := OrderedRead.pair l event t
  have op : p[q.exchange.test.index]? = some (symbol q.exchange.test.name) := by
    unfold OrderedRead.valid at ok
    split at ok <;> try contradiction
    simp only [Exchange.Change.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2.1.1.1.1.2
  intro v typed s log
  cases v <;> try contradiction
  rename_i n
  obtain ⟨d⟩ := ordinary (.integer n) trivial s log
  refine ⟨⟨d.order,d.typed,?_,d.pred⟩⟩
  have order : d.order = some (compare n 0) := d.typed
  rw [order]
  change scalar p vm (send t.op 1) (.live (put (put s (.integer 0)) (.integer n)) log) =
    boolean s log (compareZero ((some (compare n 0)).map Ordering.swap) t)
  rw [← (Arithmetic.sign n t).2.1]
  have eval := Integers.comparison ops op 0 n s log
  cases t <;> exact eval

-- Every visit uses the local value at this very entry. No property
-- of another read, call or slot follows from this authorization.
theorem orderedRead {args : List String} {p : Pool} {b : Body} {l : Label}
    {event : Nat} {t : Test} (ok : authorized args p b (.reversed l event t))
    (notNumeric : Site.numeric args p b l = false) :
    ∃ n, l = word "getlocal_WC_0" (n+3) ∧
      Operands.identify (OrderedRead.pair l event t).expression.toList.reverse = some (.slot n) ∧
      ∀ {H : Type} (vm : Runtime H) (s : State H) (log : History),
        Integers.supplied p vm s (.slot n) → Integers.comparisons p vm →
        Source.Standard p vm Arithmetic.integers false t.reverse →
        Exec.Local p vm s log (.reversed l event t) := by
  have valid := OrderedRead.needed ok notNumeric
  obtain ⟨_,⟨n,_,load,_,_,slot⟩,_⟩ := OrderedRead.components valid
  refine ⟨n,load,slot,?_⟩
  intro H vm s log input ops ordinary
  obtain ⟨v,read,typed⟩ := input
  refine ⟨n,v,load,read,orderedRead_standard valid ops ordinary _ ?_ s log⟩
  cases v <;> trivial

-- Input properties used by the entry checker are shared even when
-- the source is a join of several assignments or formal arguments.
theorem orderedRead_requires {args : List String} {a : Image} {l : Label}
    {event i : Nat} {t : Test} {H : Type} {host : Host H}
    {s : State H} {x n : Nat} {src : Binding.Requirement}
    (ok : OrderedRead.valid args a.pool (atIndex a i) l event t)
    (load : l = word "getlocal_WC_0" (n+3))
    (typed : Binding.Holds a host s x i n Integers.integer src)
    (ops : Integers.comparisons a.pool (host.vm i))
    (ordinary : Source.Standard a.pool (host.vm i) Arithmetic.integers false t.reverse) :
    numbers.requires args a host s x i ⟨.slot n src,true,t⟩ := by
  subst l
  refine ⟨Arithmetic.integers,orderedRead_standard ok ops ordinary,?_⟩
  have same : Source.IsNumber Arithmetic.integers = Integers.integer := by
    funext v
    cases v <;> rfl
  rw [same]
  exact typed

end Site.Exec.Stack.Context
