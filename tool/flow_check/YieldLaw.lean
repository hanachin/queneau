import experiments.RepeatIBF

/-! A synchronous block call with an explicit contract for each reachable
    read of the guarded parameter. The condition may be edited alone, or
    together with the two edits to the raised exception in a Git diff. -/
namespace YieldLaw
open Flow.Machine Contexts Site Handlers
open Repeat (Scope inputKey)

-- A Cop may already have run by the time the condition is edited.
inductive Change where
  | original | edited | changed
  deriving DecidableEq

def Change.choose (change : Change) (after : Bool) {α : Type} (old new : α) : α :=
  match change with
  | .original => old
  | .edited => new
  | .changed => if after then new else old

structure Edits where
  message : Change
  factory : Change

def Edits.arm (e : Edits) (p : Composition.Plan) (after : Bool) :=
  (p.setup ++ e.message.choose after p.message.old p.message.new) ++
    e.factory.choose after Composition.Before Composition.After

def Edits.region (e : Edits) (p : Branches.Plan) (after : Bool) : Region :=
  ⟨if after then p.gate.new else p.gate.old,e.arm p.yes after⟩

def policy (e : Edits) (args : List String) (pool : Site.Pool) (b : Body)
    (p : Branches.Plan) (s : Scope) : Bool :=
  Repeat.inputAllowed args pool b p.gate s && (sym pool p.gate.mid).isSome &&
  (e.message != .changed || (args.contains "string-concatenation" && authorized args pool b p.yes.message)) &&
  (e.factory != .changed || (args.contains "exception-construction" &&
    authorized args pool b (.exception (p.yes.setup ++ p.yes.message.old) 1)))

def spec (e : Edits) : Pair.Spec Scope :=
  {Repeat.spec with policy := policy e, makeRegion := e.region}

-- This search is only a hint. Pair.certify rechecks the caller, all
-- other ISeqs, both arms and their catch tables, and every permission.
def suggest (a b : Image) : Option Edits := do
  let i := (a.bodies.zip b.bodies).findIdx (fun (x,y) => decide (x ≠ y))
  let p ← Repeat.spec.plan (← a.bodies[i]?)
  let l ← Repeat.decode a i
  let r ← Repeat.decode b i
  let choices := [Change.original,.edited,.changed]
  for msg in choices do
    for ctor in choices do
      let e : Edits := ⟨msg,ctor⟩
      if l.body = e.region p false ∧ r.body = e.region p true then return e
  none

def Evidence (args : List String) (a b : Image) :=
  ∃ e t, Pair.Covered (spec e) args a b t

def check (args : List String) (a b : Image) : Option (PLift (Evidence args a b)) := do
  let e ← suggest a b
  let ⟨t,h⟩ ← Pair.certify (spec e) args a b
  return ⟨e,t,h⟩

def verify (args : List String) (left right : IBF.Input) : Except String (Option Nat) := do
  let some a ← Site.read left | return none
  let some b ← Site.read right | return none
  return (check args a b).map fun _ => 1

-- A truthy argument suffices for both shapes. The weaker non-false
-- contract is enough only for a stored intermediate value, where nil
-- encounters the same interrupt checkpoints on both sides.
def Promised (args : List String) (visit name : String) (v : Value) :=
  (inputKey visit name true ∈ args → v ≠ .bool false ∧ v ≠ .nil) ∧
  (inputKey visit name false ∈ args → v ≠ .bool false)

variable {W E : Type}

theorem gate_ready {args visit name} {g : Branches.Gate}
    (allow : Repeat.permits args visit name g.saved)
    (env : Branches.Env W E) (w : W)
    (h : Promised args visit name (env.runtime.read g.slot w)) :
    Branches.eval env.runtime g.old [] w = Branches.eval env.runtime g.new [] w := by
  simp only [Repeat.permits,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at allow
  rcases allow with yes | ⟨saved,nf⟩
  · exact (Branches.aligned _ _ _ (h.1 yes).1).mpr (fun _ nil => False.elim ((h.1 yes).2 nil))
  · apply (Branches.aligned _ _ _ (h.2 nf)).mpr
    intro direct
    simp [direct] at saved

open Composition
variable (ops : Composition.Runtime W E)

-- An unchanged expression just has to execute in the model (possibly
-- raising). It need not be interchangeable with a different expression.
def MessageReady (c : Change) (p : Plan) (cls : Value) (w : W) (out : Outcome W E) :=
  if c = .changed then Converted ops p w out else
    Site.run (Composition.step ops) (c.choose false p.message.old p.message.new)
      (.live [cls,ops.self] w) = push [cls,ops.self] out

def Ready (e : Edits) (p : Plan) (w : W) :=
  ∀ cls u, ops.lookup p.path w = .ok cls u →
    ∃ out, MessageReady ops e.message p cls u out ∧
      ∀ msg t, out = .ok msg t → e.factory = .changed → Factory ops cls msg t

theorem messages (c : Change) (p : Plan) (cls : Value) (w : W) (out : Outcome W E)
    (h : MessageReady ops c p cls w out) :
    let eval := fun after => Site.run (Composition.step ops)
      (c.choose after p.message.old p.message.new) (.live [cls,ops.self] w)
    eval false = push [cls,ops.self] out ∧ eval true = push [cls,ops.self] out := by
  cases c with
  | changed => exact message ops p _ w out (by simpa [MessageReady] using h)
  | original | edited => exact ⟨h,h⟩

theorem factories (c : Change) (cls msg : Value) (w : W)
    (h : c = .changed → Factory ops cls msg w) :
    let eval := fun after => Site.run (Composition.step ops)
      (c.choose after Before After) (.live [msg,cls,ops.self] w)
    Ends (eval false) (eval true) := by
  have finish (o : Outcome W E) : Ends (raiseWith ops ops.self o) (raiseWith ops ops.self o) := by
    cases o <;> exact ⟨_,_,rfl,rfl⟩
  cases c with
  | changed => exact factory ops cls msg w [] (h rfl)
  | edited => exact finish (ops.classException cls msg w)
  | original =>
    let f := Composition.step ops (send "raise" 1 20)
    change Ends (f (push [ops.self] (ops.construct cls msg w))) (f (push [ops.self] (ops.construct cls msg w)))
    cases ops.construct cls msg w with
    | exit => exact ⟨_,_,rfl,rfl⟩
    | ok obj u => exact finish (ops.instanceException obj u)

theorem arm_join (e : Edits) (p : Plan) (w : W) (ready : Ready ops e p w) :
    Ends (Site.run (Composition.step ops) (e.arm p false) (.live [] w))
      (Site.run (Composition.step ops) (e.arm p true) (.live [] w)) := by
  have setup : Site.run (Composition.step ops) p.setup (.live [] w) =
      push [ops.self] (ops.lookup p.path w) := rfl
  unfold Edits.arm
  rw [Array.append_assoc, Array.append_assoc, Site.append, Site.append _ p.setup, setup]
  cases found : ops.lookup p.path w with
  | exit err u => exact ⟨err,u,stopped ops _ err u,stopped ops _ err u⟩
  | ok cls u =>
    obtain ⟨out,text,ctor⟩ := ready cls u found
    exact cut ops Ends (fun err t => ⟨err,t,rfl,rfl⟩) (messages ops e.message p cls u out text)
      (fun msg t ok => factories ops e.factory cls msg t (ctor msg t ok))

def AtEntry (args : List String) (name : String) (e : Edits) (t : Repeat.Ticket)
    (env : Branches.Env W E) (w : W) :=
  Promised args t.shape.visit name (env.runtime.read t.plan.gate.slot w) ∧
  ∀ u, Branches.eval env.runtime t.plan.gate.old [] w = .arm true u → Ready env.ops e t.plan.yes u

theorem body_join {args name} (e : Edits) (t : Repeat.Ticket) (env : Branches.Env W E) (w : W)
    (allow : Repeat.permits args t.shape.visit name t.plan.gate.saved)
    (h : AtEntry args name e t env w) :
    Branches.Joined (Handlers.runBody env (e.region t.plan false) w)
      (Handlers.runBody env (e.region t.plan true) w) := by
  unfold Handlers.runBody
  refine Branches.fork (gate_ready (g := t.plan.gate) allow env w h.1)
    (Branches.valid env.runtime t.plan.gate w) ?_
  intro b u hit
  cases b with
  | false => exact ⟨.ok .nil u,rfl,rfl⟩
  | true =>
    obtain ⟨err,z,l,r⟩ := arm_join env.ops e t.plan.yes u (h.2 u hit)
    exact ⟨.exit err z,l,r⟩

-- The call contract is represented by Repeat.Runtime's synchronous
-- request/response protocol. Each reachable read, including retries,
-- must satisfy the named input contract. No premise about unused arms.
def EachEntry (args : List String) (name : String) (e : Edits) (t : Repeat.Ticket)
    (r : Repeat.Runtime W E) (env : Branches.Env W E) (w : W) :=
  ∀ i k u, Repeat.run r env (t.program false e.region) w i = some (.entry k u) →
    ∀ v, Repeat.start r t.shape k u = .body v → AtEntry args name e t env (r.enter k v)

theorem sound {args a b} (h : Evidence args a b) :
    ∃ e t name x, Pair.Covered (spec e) args a b t ∧ a.bodies[t.index]? = some x ∧
      ("sync-yield:" ++ t.shape.visit) ∈ args ∧
      Repeat.parameter a.pool x t.plan.gate = some name ∧
      Repeat.permits args t.shape.visit name t.plan.gate.saved ∧
      (e.message = .changed → "string-concatenation" ∈ args) ∧
      (e.factory = .changed → "exception-construction" ∈ args) ∧
      ∀ {W E : Type} (r : Repeat.Runtime W E) (env : Branches.Env W E) w,
        EachEntry args name e t r env w →
        Repeat.Agreement r env (t.program false e.region) (t.program true e.region) w := by
  obtain ⟨e,t,cov⟩ := h
  obtain ⟨x,y,hx,_,_,pol,sync,⟨ln,_,_⟩,⟨lm,_,_⟩⟩ := cov.2.2.2
  change policy e args a.pool x t.plan t.shape = true at pol
  simp only [policy,Bool.and_eq_true] at pol
  obtain ⟨⟨⟨input,_⟩,text⟩,ctor⟩ := pol
  unfold Repeat.inputAllowed at input
  cases hp : Repeat.parameter a.pool x t.plan.gate with
  | none => simp [hp] at input
  | some name =>
    rw [hp] at input
    have allow : Repeat.permits args t.shape.visit name t.plan.gate.saved := input
    refine ⟨e,t,name,x,cov,hx,?_,hp,allow,?_,?_,?_⟩
    · simpa [spec,Repeat.spec] using sync
    · intro edit
      simp [edit] at text
      exact text.1
    · intro edit
      simp [edit] at ctor
      exact ctor.1
    · intro W E r env w ready
      apply Repeat.rounds_of_join r env _ _ t.shape w ln lm
      intro i k u hu v hv
      exact body_join e t env _ allow (ready i k u hu v hv)

theorem binary {args : List String} {left right : IBF.Input} {n : Nat}
    (ok : verify args left right = .ok (some n)) :
    n = 1 ∧ ∃ a b, Site.read left = .ok (some a) ∧ Site.read right = .ok (some b) ∧
      Evidence args a b := by
  cases hl : Site.read left <;> simp [verify,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i a
  cases a <;> simp at ok
  rename_i a
  cases hr : Site.read right <;> simp [hr] at ok
  rename_i b
  cases b <;> simp at ok
  rename_i b
  cases hc : check args a b with
  | none => simp [hc] at ok
  | some cert =>
    simp [hc] at ok
    exact ⟨ok.symm,a,b,rfl,rfl,cert.down⟩

end YieldLaw
