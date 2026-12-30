import GuardedArguments

/-! Relate a guarded read on a method's required first argument to a
    value just produced in its caller. Check the actual transfer and
    leave dispatch and the result's runtime properties to the host. -/
namespace GuardedNumbers.Forward
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

variable {H : Type} {a b : Image} {caller host : Host H} {initial : Process H}
  {i j pc : Nat} {s t : State H} {source target : String} {l : Label}

-- Only the producer must be an external operation. Other labels may
-- be routed, including the call about to consume this exact result.
theorem previous_send {body : Body} {allow : Label → Bool}
    (ok : preceding body (fun _ => true) [l] pc) (allowed : allow l) :
    preceding body allow [l] pc := by
  simp only [preceding,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at ok ⊢
  obtain ⟨⟨first,clear⟩,edges⟩ := ok
  have sameLabel (op : Op) (mem : op ∈ body.code.toList) (edge : reaches op pc) :
      op.label = l ∧ op.dest.isNone := by
    simpa [edge] using edges op mem
  refine ⟨⟨first,?_⟩,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro resumed
    simp only [resumeAt,Bool.or_eq_true,List.any_eq_true] at resumed
    rcases resumed with revive | ⟨op,mem,h⟩
    · have := Bool.eq_false_iff.mp clear
      exact this (by simp [resumeAt,List.any_eq_true.mpr revive])
    · simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
      have same := sameLabel op mem (by simp [reaches,h.1])
      simp [same.1,allowed] at h
  · intro op mem
    by_cases edge : reaches op pc
    · obtain ⟨same,direct⟩ := sameLabel op mem edge
      simp [same,direct,allowed]
    · simp [edge]

def plain (body : Body) :=
  match (signature body).1.toList with
  | [1,flags,1,1,0,0,_] =>
    positionalFlags flags 1 && 1 ≤ (signature body).2 && entries body == [0]
  | _ => false

def methodName (a : Image) (j : Nat) : Option String := do
  let b ← a.bodies[j]?
  guard (b.frame.metadata[0]? == some 1)
  String.fromUTF8? (← a.pool[← b.frame.metadata[9]?]?).bytes

def called (pool : Machine.Pool) : Label → Option String
  | ⟨"send",_,[.call (n+1) 20 1 [],.word 0]⟩ => sym pool n
  | _ => none

structure Edge where
  index : Nat
  pc : Nat
  last : Label
  send : Label
  target : Nat
  deriving DecidableEq

def Edge.fromPC (e : Edge) := previous e.pc e.last

def Edge.Valid (e : Edge) (a : Image) (producer consumer : String) : Prop :=
  let src := atIndex a e.index
  e.index < a.bodies.size ∧ e.target < a.bodies.size ∧
  (fetch src e.fromPC).map Op.label = some e.last ∧
  (fetch src e.pc).map Op.label = some e.send ∧
  Argument.subject a.pool e.last = some producer ∧
  called a.pool e.send = some consumer ∧
  preceding src (fun _ => true) [e.last] e.pc ∧
  methodName a e.target = some consumer ∧ plain (atIndex a e.target)

instance (e : Edge) (a : Image) (source target : String) : Decidable (e.Valid a source target) := by
  unfold Edge.Valid
  dsimp only
  infer_instance

def inspect (a b : Image) (source target : String) (i pc j : Nat) : Option Edge := do
  let src := atIndex a i
  let op ← fetch src pc
  let last ← Local.before src pc
  let e := Edge.mk i pc last.label op.label j
  if e.Valid a source target ∧ e.Valid b source target then some e else none

variable {e : Edge}

theorem inspected (ok : inspect a b source target i pc j = some e) :
    e.index = i ∧ e.pc = pc ∧ e.target = j ∧ e.Valid a source target ∧ e.Valid b source target := by
  simp [inspect,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,cert,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,cert⟩

theorem reached (ok : e.Valid a source target)
    (init : Started a initial) (allow : caller.router.allow a.pool e.index e.last)
    (visit : At a caller initial e.index e.pc s) :
    ∃ u k, At a caller initial e.index e.fromPC u ∧
      (step a.pool (caller.vm e.index) e.last u).2 = .take k s := by
  obtain ⟨_,_,_,_,_,_,prev,_⟩ := ok
  cases past init visit (previous_send prev allow) with
  | step _ seen sent _ => exact ⟨_,_,seen,sent⟩

theorem assigned {body : Body} (ok : plain body) (d : Router H) (z : Value) (w : H) :
    ∃ locals, bindMethod d (signature body) [z] w = some (0,locals,w) := by
  unfold plain at ok
  generalize signature body = sig at *
  obtain ⟨fields,size⟩ := sig
  dsimp at ok
  split at ok
  · rename_i flags last shape
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    simp [bindMethod,bindPositional,shape,ok.1.1,ok.1.2,guard]
  · contradiction

#print axioms previous_send
#print axioms inspected
#print axioms reached
#print axioms assigned

variable {req : Request H} {z : Value} {tail : List Value}

-- Bind one ordinary positional argument. No rest array or default
-- initializer can intervene before the first instruction of the callee.
theorem passed (ok : e.Valid a source target)
    (top : s.stack = z :: tail)
    (made : prepare caller.router a.pool (signatures a) e.index e.send s = some req)
    (dest : req.target = e.target) :
    Local.values e.send s = [z] ∧ req.ordinal = 0 ∧
      req.callee.world = s.world ∧ req.callee.stack = [] := by
  obtain ⟨_,_,_,_,_,name,_,_,shape⟩ := ok
  rw [← dest] at shape
  have arg : Local.values e.send s = [z] := by
    unfold called at name
    split at name
    · rename_i kind n eq
      rw [eq]
      simp [Local.values,top]
    · contradiction
  have bound := (Local.supplied_args made).2
  obtain ⟨locals,simple⟩ := assigned shape caller.router z s.world
  rw [arg,simple] at bound
  simp only [Option.some.injEq,Prod.mk.injEq] at bound
  refine ⟨arg,bound.1.symm,bound.2.2.symm,?_⟩
  unfold prepare at made
  split at made
  · simp [Option.bind_eq_some_iff,guard] at made
    obtain ⟨_,h⟩ := made
    split at h
    · simp [Option.bind_eq_some_iff] at h
      obtain ⟨_,_,_,_,_,_,rfl⟩ := h
      rfl
    · contradiction
  · contradiction

-- The property is attached to the result and world of this execution
-- of the producer. A trap at the producer does not forward a value.
def Produced (a : Image) (caller : Host H) (initial : Process H)
    (e : Edge) (property : H → Value → Prop) :=
  ∀ u, At a caller initial e.index e.fromPC u → ∀ k v,
    (step a.pool (caller.vm e.index) e.last u).2 = .take k v →
    ∃ value rest, v.stack = value :: rest ∧ property v.world value

variable {property : H → Value → Prop} {method : String}

-- It suffices to establish the property when the result really is
-- used to enter the checked target. An unsuccessful dispatch, or
-- another receiver selecting a different definition, is irrelevant.
def Used (a : Image) (caller : Host H) (initial : Process H)
    (e : Edge) (property : H → Value → Prop) :=
  ∀ u, At a caller initial e.index e.fromPC u → ∀ k v,
    (step a.pool (caller.vm e.index) e.last u).2 = .take k v →
    At a caller initial e.index e.pc v → ∀ request,
    prepare caller.router a.pool (signatures a) e.index e.send v = some request →
    request.target = e.target →
    ∃ value rest, v.stack = value :: rest ∧ property v.world value

theorem used (produced : Produced a caller initial e property) :
    Used a caller initial e property := by
  intro u seen k v step _ _ _ _
  exact produced u seen k v step

#print axioms used

theorem argument (ok : e.Valid a source target) (init : Started a initial)
    (allow : caller.router.allow a.pool e.index e.last)
    (visit : At a caller initial e.index e.pc s)
    (made : prepare caller.router a.pool (signatures a) e.index e.send s = some req)
    (dest : req.target = e.target)
    (out : Used a caller initial e property) :
    req.ordinal = 0 ∧ req.callee.world = s.world ∧ req.callee.stack = [] ∧
    ∃ z, Local.values e.send s = [z] ∧ property req.callee.world z := by
  obtain ⟨u,k,prev,go⟩ := reached ok init allow visit
  obtain ⟨v,rest,top,prop⟩ := out u prev k s go visit req made dest
  obtain ⟨arg,pos,world,empty⟩ := passed ok top made dest
  exact ⟨pos,world,empty,v,arg,world.symm ▸ prop⟩

#print axioms passed
#print axioms argument

abbrev Rows := Context.Rows (Demand × Argument.Call)
abbrev Claim := Context.Claim (Demand × Argument.Call)

-- Restrict this experiment to one guarded comparison in the callee.
-- No unrelated claim can be dropped from the selected row.
def verifies (a b : Image) (rows : Rows) (e : Edge) (method : String) (r : Claim) : Prop :=
  rows[e.target]? = some [r] ∧ r.index = e.target ∧ r.demand.1.root = e.target ∧
  Argument.inspect a b r.index r.demand.1 method = some r.demand.2 ∧ r.demand.2.argument = 0

def link (a b : Image) (rows : Rows) (e : Edge) (method : String) : Option Claim := do
  let some [r] := rows[e.target]? | none
  if r.index = e.target ∧ r.demand.1.root = e.target ∧
     Argument.inspect a b r.index r.demand.1 method = some r.demand.2 ∧ r.demand.2.argument = 0 then
    some r
  else none

variable {r : Claim} {rows : Rows} {args : List String} {left right : IBF.Input}

theorem verified (ok : link a b rows e method = some r) : verifies a b rows e method r := by
  unfold link at ok
  split at ok <;> try contradiction
  rename_i candidate row
  split at ok <;> try contradiction
  cases ok
  exact ⟨row,by assumption⟩

def Contract (a : Image) (host : Host H) (i : Nat) (source : Label)
    (property : H → Value → Prop) :=
  ∀ (base : State H) z, base.stack = [] → property base.world z → ∀ k v,
    (step a.pool (host.vm i) source {base with stack := [z]}).2 = .take k v →
    ∃ w tail, v.stack = w :: tail ∧ optionalInt w

-- Narrower than a promise about all operations named blksize: the
-- receiver must satisfy the property where that send starts.
theorem sufficient (valid : e.Valid a source target)
    (attached : link a b rows e method = some r)
    (init : Started a initial) (allow : caller.router.allow a.pool e.index e.last)
    (visit : At a caller initial e.index e.pc s)
    (made : prepare caller.router a.pool (signatures a) e.index e.send s = some req)
    (dest : req.target = e.target)
    (out : Used a caller initial e property)
    (typed : Contract a host e.target r.demand.1.store.source property) :
    Argument.Returns a host req.callee r.index r.demand.2 r.demand.1.store.source := by
  obtain ⟨_,index,_,call,first⟩ := verified attached
  obtain ⟨_,_,empty,z,arg,prop⟩ := argument valid init allow visit made dest out
  rw [index,← dest] at call ⊢
  apply Argument.from_call call made
  intro v one
  rw [first,arg] at one
  simp only [List.getElem?_cons_zero,Option.some.injEq] at one
  rw [← one,empty,dest]
  exact typed _ z empty prop

-- Method-entry callbacks can run after argument binding but before
-- the first bytecode. A resumed callback need only preserve this
-- receiver, its property in the resumed world and the operand stack.
def Preserves (property : H → Value → Prop) (slot : Nat) (before after : State H) :=
  after.stack = before.stack ∧
  ∀ z, before.locals[slot]? = some z → property before.world z →
    after.locals[slot]? = some z ∧ property after.world z

theorem unchanged : Preserves property i s s := ⟨rfl,fun _ h p => ⟨h,p⟩⟩

theorem on_entry (valid : e.Valid a source target)
    (attached : link a b rows e method = some r)
    (init : Started a initial) (allow : caller.router.allow a.pool e.index e.last)
    (visit : At a caller initial e.index e.pc s)
    (made : prepare caller.router a.pool (signatures a) e.index e.send s = some req)
    (dest : req.target = e.target) (out : Used a caller initial e property)
    (kept : Preserves property r.demand.2.slot req.callee t) :
    t.stack = [] ∧ ∃ z, s.stack.head? = some z ∧
      t.locals[r.demand.2.slot]? = some z ∧ property t.world z := by
  obtain ⟨_,index,_,call,first⟩ := verified attached
  obtain ⟨_,_,empty,z,arg,prop⟩ := argument valid init allow visit made dest out
  rw [index,← dest] at call
  have slot := Local.method_slot (Argument.checked call).1.1 (Local.supplied_args made).2
  rw [arg,first] at slot
  refine ⟨kept.1.trans empty,z,?_,kept.2 z slot prop⟩
  obtain ⟨_,_,_,_,_,name,_⟩ := valid
  unfold called at name
  split at name
  · rename_i ev n eq
    rw [eq] at arg
    cases stack : s.stack <;> simp [Local.values,stack] at arg
    simp [arg]
  · contradiction

theorem resumed (typed : Contract a host r.index r.demand.1.store.source property)
    (given : t.stack = [] ∧ ∃ z, s.stack.head? = some z ∧
      t.locals[r.demand.2.slot]? = some z ∧ property t.world z) :
    Argument.Returns a host t r.index r.demand.2 r.demand.1.store.source := by
  obtain ⟨empty,z,_,slot,prop⟩ := given
  intro v eq
  rw [slot] at eq
  cases eq
  rw [empty]
  exact typed t _ empty prop

-- The same send prepares the same request in both images. For
-- this particular dynamic target, the selected row proves agreement
-- of the callee executions starting at the bound argument.
theorem callee {domain : Nat → Prop}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (checked : (Argument.scheme b method 0).audit 128 args left right = .ok (some rows))
    (found : inspect a b source target i pc j = some e)
    (attached : link a b rows e method = some r)
    (init : Started a initial) (allow : caller.router.allow a.pool e.index e.last)
    (visit : At a caller initial e.index e.pc s)
    (made : prepare caller.router a.pool (signatures a) e.index e.send s = some req)
    (dest : req.target = e.target)
    (out : Used a caller initial e property)
    (typed : Contract a host e.target r.demand.1.store.source property)
    (kept : Preserves property r.demand.2.slot req.callee t)
    (privateSlot : Local.Private a host r.index r.demand.1.slot)
    (ops : Source.Standard a.pool (host.vm r.index) domain false r.demand.1.test)
    (calls : Scope.Opaque a host) :
    prepare caller.router b.pool (signatures b) e.index e.send s = some req ∧
    req.ordinal = 0 ∧ (entries (atIndex a e.target))[req.ordinal]? = some 0 ∧
    (entries (atIndex b e.target))[req.ordinal]? = some 0 ∧
    Agreement a b host (start e.target 0 t) (start e.target 0 t) := by
  obtain ⟨_,_,_,valid,other⟩ := inspected found
  obtain ⟨⟨n,proof⟩,_,_,all⟩ := Argument.file pair checked
  obtain ⟨_,_,same,image⟩ := linked_image proof
  rw [pair] at same
  cases same
  have zero : ∀ body, plain body → entries body = [0] := by
    intro body yes
    unfold plain at yes
    split at yes
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).2
    · contradiction
  have ord := (argument valid init allow visit made dest out).1
  have ⟨_,bound,_,_,_,_,_,_,leftPlain⟩ := valid
  obtain ⟨_,_,_,_,_,_,_,_,rightPlain⟩ := other
  refine ⟨?_,ord,?_,?_,?_⟩
  · rw [← prepare_same image.connections]
    exact made
  · rw [ord,zero _ leftPlain]
    rfl
  · rw [ord,zero _ rightPlain]
    rfl
  obtain ⟨cs,atRow,cert⟩ := all e.target bound
  rw [(verified attached).1] at atRow
  cases atRow
  apply cert _ _ _ _ (.inl ⟨rfl,rfl⟩) calls
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨privateSlot,⟨domain,ops⟩,?_⟩
  have entered := on_entry valid attached init allow visit made dest out kept
  exact resumed (by rw [(verified attached).2.1]; exact typed) entered

#print axioms verified
#print axioms sufficient
#print axioms unchanged
#print axioms on_entry
#print axioms resumed
#print axioms callee

-- Scan every send with the same static name, including arities and
-- flags which we cannot handle. The dynamic target is still checked
-- in the theorem for each actual invocation.
def sends (a : Image) (name : String) : List (Nat × Nat) :=
  a.bodies.toList.zipIdx.flatMap fun (body,index) =>
    body.code.toList.filterMap fun op => do
      let ⟨"send",_,.call (n+1) _ _ _ :: _⟩ := op.label | none
      guard (sym a.pool n == some name)
      return (index,op.pc)

def definition (a : Image) (name : String) : Option Nat := do
  let [j] := (List.range a.bodies.size).filter (fun k => methodName a k == some name) | none
  return j

def connect (a b : Image) (rows : Rows) (source target method : String)
    (j : Nat) (site : Nat × Nat) : Option (Edge × Claim) := do
  let e ← inspect a b source target site.1 site.2 j
  return (e,← link a b rows e method)

def scan (a b : Image) (rows : Rows) (source target method : String) : Option (List (Edge × Claim)) := do
  let j ← definition a target
  let places := sends a target
  guard (definition b target = some j ∧ places ≠ [] ∧ places = sends b target)
  places.mapM (connect a b rows source target method j)

-- Each returned pair carries the two facts used by 'callee'.
theorem certificates {hits : List (Edge × Claim)}
    (ok : scan a b rows source target method = some hits) (mem : (e,r) ∈ hits) :
    inspect a b source target e.index e.pc e.target = some e ∧ link a b rows e method = some r := by
  simp [scan,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨idx,_,_,mapped⟩ := ok
  generalize sends a target = places at mapped
  induction places generalizing hits with
  | nil => simp at mapped; subst hits; contradiction
  | cons p ps ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨edge,claim,first,tail,rest,rfl⟩ := mapped
    rcases List.mem_cons.mp mem with same | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      simp [connect,Option.bind_eq_some_iff] at first
      obtain ⟨found,linked⟩ := first
      obtain ⟨iEq,pcEq,targetEq,_⟩ := inspected found
      exact ⟨by rwa [iEq,pcEq,targetEq],linked⟩
    · exact ih later rest

#print axioms certificates
end GuardedNumbers.Forward
