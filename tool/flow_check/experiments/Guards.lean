import Machine

/-! Development experiment only. The observable trace retains calls, their input
    stacks, interrupt checks, exceptions and the final state. A skipped guard
    consumes no fuel in this observation. These graphs are acyclic. -/
namespace Guards
open Flow Flow.Machine

private def ins (op : String) (event := 0) : Label := ⟨op, event, []⟩
private def get (event := 0) : Label := ⟨"getlocal_WC_0", event, [.word 3]⟩
private def send (mid : Nat) (flags := 16) : Label :=
  ⟨"opt_send_without_block", 0, [.call mid flags 0 []]⟩

def literalCall (producer : Label) (mid : Nat) (before : Bool) : Graph :=
  (0, ⟨producer, [2]⟩) :: if before then
    [(2, ⟨ins "dup", [3]⟩), (3, ⟨ins "branchnil", [7,5]⟩),
     (5, ⟨send mid, [7]⟩), (7, ⟨ins "leave", []⟩)]
  else [(2, ⟨send mid, [4]⟩), (4, ⟨ins "leave", []⟩)]

def guardedLocal (mid : Nat) (before : Bool) : Graph :=
  (0, ⟨get 256, [2]⟩) :: if before then
    [(2, ⟨ins "branchunless", [12,4]⟩), (4, ⟨get 0, [6]⟩),
     (6, ⟨ins "dup", [7]⟩), (7, ⟨ins "branchnil", [13,9]⟩),
     (9, ⟨send mid, [11]⟩), (11, ⟨ins "leave" 512, []⟩),
     (12, ⟨ins "putnil", [13]⟩), (13, ⟨ins "leave" 512, []⟩)]
  else
    [(2, ⟨ins "branchunless", [9,4]⟩), (4, ⟨get 0, [6]⟩),
     (6, ⟨send mid, [8]⟩), (8, ⟨ins "leave" 512, []⟩),
     (9, ⟨ins "putnil", [10]⟩), (10, ⟨ins "leave" 512, []⟩)]

def conjunction (source : Label) (mid : Nat) (before : Bool) : Graph :=
  [(0, ⟨ins "putself" 8, [1]⟩), (1, ⟨source, [3]⟩),
   (3, ⟨⟨"setlocal_WC_0", 0, [.word 3]⟩, [5]⟩), (5, ⟨get 0, [7]⟩),
   (7, ⟨ins "dup", [8]⟩)] ++
  if before then
    [(8, ⟨ins "branchunless", [15,10]⟩), (10, ⟨ins "pop", [11]⟩),
     (11, ⟨get 0, [13]⟩), (13, ⟨send mid, [15]⟩), (15, ⟨ins "leave" 16, []⟩)]
  else
    [(8, ⟨ins "branchnil", [12,10]⟩), (10, ⟨send mid, [12]⟩),
     (12, ⟨ins "leave" 16, []⟩)]

variable {H : Type} (pool : Pool) (rt : Runtime H)

inductive Visible where
  | event (e : Event)
  | poll (stack : List Value)

def project : Log H → Trace (State H) (Result H) Visible
  | .limit s => .limit s
  | .stuck s => .stuck s
  | .stop r => .stop r
  | .emit e t =>
    if ["dup", "pop", "getlocal_WC_0", "branchnil", "branchunless"].contains e.label.opcode then
      if e.poll then .emit (.poll e.stack) (project t) else project t
    else .emit (.event e) (project t)

def observeAt (g : Graph) (pc : Nat) (s : State H) :=
  project (Flow.run g (step pool rt) 12 (some pc) s)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem sameTail {g h : Graph} {x y a b m n : Nat} {call : Label} (s : State H)
    (gx : g.lookup x = some ⟨call, [a]⟩) (hy : h.lookup y = some ⟨call, [b]⟩)
    (ga : g.lookup a = some ⟨ins "leave" m, []⟩) (hb : h.lookup b = some ⟨ins "leave" m, []⟩)
    (k : Nat) :
    Flow.run g (step pool rt) (n+2) (some x) s =
    Flow.run h (step pool rt) (k+2) (some y) s := by
  conv => lhs; rw [Flow.run, gx]
  conv => rhs; rw [Flow.run, hy]
  obtain ⟨e, act, he⟩ : ∃ e act, step pool rt call s = (e, act) := ⟨_, _, rfl⟩
  simp only [he]
  cases act with
  | stop => rfl
  | take j t =>
    cases j with
    | succ j => rfl
    | zero =>
      change Trace.emit e (Flow.run g _ (n+1) (some a) t) =
        Trace.emit e (Flow.run h _ (k+1) (some b) t)
      conv => lhs; rw [Flow.run, ga]
      conv => rhs; rw [Flow.run, hb]
      rcases t with ⟨_ | ⟨_, _ | _⟩, _, _, _⟩ <;> rfl

-- Enter after the common allocation. Its normal return must be non-nil.
theorem literal_suffix (p : Label) (mid : Nat) (s : State H) (v : Value) (h : v ≠ .nil) :
    let t := { s with stack := v :: s.stack }
    observeAt pool rt (literalCall p mid true) 2 t =
    observeAt pool rt (literalCall p mid false) 2 t := by
  intro t
  have tail := sameTail pool rt (g := literalCall p mid true) (h := literalCall p mid false)
    (x := 5) (y := 2) (a := 7) (b := 4) (call := send mid) (m := 0) (n := 8) t
    rfl rfl rfl rfl 10
  have projected := congrArg (@project H) tail
  subst t
  cases v <;> first | contradiction | exact projected

private def effect (result : Except (Result H) (State H)) : Move H :=
  match result with
  | .ok s => .take 0 s
  | .error e => .stop e

-- Block entry, with the sole local bound to any Ruby value.
theorem local_guard (mid : Nat) (s : State H) (v : Value) :
    let t := {s with stack := [], locals := #[v]}
    observeAt pool rt (guardedLocal mid true) 0 t =
    observeAt pool rt (guardedLocal mid false) 0 t := by
  intro t
  have tail := sameTail pool rt (g := guardedLocal mid true) (h := guardedLocal mid false)
    (x := 9) (y := 6) (a := 11) (b := 8) (call := send mid) (m := 512) (n := 5)
    {t with stack := [v]} rfl rfl rfl rfl 7
  have eq := congrArg (@project H) tail
  have skip (u : State H) := sameTail pool rt (g := guardedLocal mid true)
    (h := guardedLocal mid false) (x := 12) (y := 9) (a := 13) (b := 10)
    (call := ins "putnil") (m := 512) (n := 8) u rfl rfl rfl rfl 8
  have taken (hv : v.truth = false) :
      observeAt pool rt (guardedLocal mid true) 0 t =
      observeAt pool rt (guardedLocal mid false) 0 t := by
    have branchStep : step pool rt (ins "branchunless") {t with stack := [v]} =
        (⟨ins "branchunless", [v], true⟩, effect (rt.interrupt t)) := by
      cases v with
      | nil => rfl
      | bool b => cases b <;> first | contradiction | rfl
      | _ => contradiction
    change project (Flow.run (guardedLocal mid true) (step pool rt) 11 (some 2)
                        {t with stack := [v]}) =
           project (Flow.run (guardedLocal mid false) (step pool rt) 11 (some 2)
                        {t with stack := [v]})
    have left : (guardedLocal mid true).lookup 2 = some ⟨ins "branchunless", [12,4]⟩ := rfl
    have right : (guardedLocal mid false).lookup 2 = some ⟨ins "branchunless", [9,4]⟩ := rfl
    conv => lhs; rw [Flow.run, left]
    conv => rhs; rw [Flow.run, right]
    simp only [branchStep]
    cases rt.interrupt t with
    | error => rfl
    | ok u =>
      have same := congrArg (fun x => Trace.emit (Visible.poll [v]) (project x)) (skip u)
      exact same
  subst t
  cases v with
  | nil => exact taken rfl
  | bool b => cases b; exact taken rfl; exact eq
  | _ => exact eq

-- After the same call and assignment. The caller must justify the hypothesis.
theorem and_suffix (source : Label) (mid : Nat) (s : State H) (v : Value) (h : v ≠ .bool false) :
    let t := {s with stack := [], locals := #[v]}
    observeAt pool rt (conjunction source mid true) 5 t =
    observeAt pool rt (conjunction source mid false) 5 t := by
  intro t
  have tail := sameTail pool rt (g := conjunction source mid true)
    (h := conjunction source mid false) (x := 13) (y := 10) (a := 15) (b := 12)
    (call := send mid) (m := 16) (n := 5) {t with stack := [v]} rfl rfl rfl rfl 7
  have eq := congrArg (@project H) tail
  subst t
  cases v with
  | bool b => cases b; contradiction; exact eq
  | integer | ref => exact eq
  | nil =>
    let u := {s with stack := [Value.nil], locals := #[Value.nil]}
    let d := {u with stack := [Value.nil, .nil]}
    change project (Flow.run (conjunction source mid true) (step pool rt) 10 (some 8) d) =
           project (Flow.run (conjunction source mid false) (step pool rt) 10 (some 8) d)
    have left : (conjunction source mid true).lookup 8 =
        some ⟨ins "branchunless", [15,10]⟩ := rfl
    have right : (conjunction source mid false).lookup 8 =
        some ⟨ins "branchnil", [12,10]⟩ := rfl
    have first : step pool rt (ins "branchunless") d =
        (⟨ins "branchunless", d.stack, true⟩, effect (rt.interrupt u)) := rfl
    have second : step pool rt (ins "branchnil") d =
        (⟨ins "branchnil", d.stack, true⟩, effect (rt.interrupt u)) := rfl
    conv => lhs; rw [Flow.run, left]
    conv => rhs; rw [Flow.run, right]
    simp only [first, second]
    cases rt.interrupt u with
    | error => rfl
    | ok r => rcases r with ⟨_ | ⟨_, _ | _⟩, _, _, _⟩ <;> rfl

theorem same_branch_iff (v : Value) :
    branch "branchunless" v = branch "branchnil" v ↔ v ≠ .bool false := by
  cases v with
  | bool b => cases b <;> decide
  | _ => simp [branch, Value.truth]

-- The common operation can raise. A successful operation must leave exactly
-- one value on the stack and establish the condition for the suffix.
def Produces (test : State H → Value → Prop) : Move H → Prop
  | .stop _ => True
  | .take k s => k = 0 ∧ ∃ v, s.stack = [v] ∧ test s v

private theorem continueAfter {g h : Graph} {pc next : Nat} {op : Label} (s : State H)
    (fuel : Nat) (test : State H → Value → Prop)
    (left : g.lookup pc = some ⟨op, [next]⟩) (right : h.lookup pc = some ⟨op, [next]⟩)
    (produces : Produces test (step pool rt op s).2)
    (rest : ∀ (u : State H) (v : Value), u.stack = [v] → test u v →
      project (Flow.run g (step pool rt) fuel (some next) u) =
      project (Flow.run h (step pool rt) fuel (some next) u)) :
    project (Flow.run g (step pool rt) (fuel+1) (some pc) s) =
    project (Flow.run h (step pool rt) (fuel+1) (some pc) s) := by
  conv => lhs; rw [Flow.run, left]
  conv => rhs; rw [Flow.run, right]
  obtain ⟨e, act, he⟩ : ∃ e act, step pool rt op s = (e, act) := ⟨_, _, rfl⟩
  simp only [he] at produces ⊢
  cases act with
  | stop => rfl
  | take k u =>
    obtain ⟨rfl, v, st, ok⟩ := produces
    have eq := rest u v st ok
    simp only [project, List.getElem?_cons_zero, eq]

def entry (g : Graph) (fuel : Nat) (s : State H) :=
  project (Flow.run g (step pool rt) fuel (some 0) s)

theorem literal_entry (p : Label) (mid : Nat) (s : State H)
    (alloc : Produces (fun _ v => v ≠ .nil) (step pool rt p s).2) :
    entry pool rt (literalCall p mid true) 13 s =
    entry pool rt (literalCall p mid false) 13 s := by
  apply continueAfter pool rt (pc := 0) (next := 2) (op := p) s 12 _ rfl rfl alloc
  rintro ⟨stack, locals, self, world⟩ v st hv
  change stack = [v] at st
  subst stack
  exact literal_suffix pool rt p mid ⟨[], locals, self, world⟩ v hv

def suitable (s : State H) (v : Value) : Prop :=
  (∃ old, s.locals = #[old]) ∧ v ≠ .bool false

theorem and_entry (source : Label) (mid : Nat) (s : State H)
    (call : Produces suitable (step pool rt source {s with stack := [s.self]}).2) :
    let t := {s with stack := []}
    entry pool rt (conjunction source mid true) 15 t =
    entry pool rt (conjunction source mid false) 15 t := by
  intro t
  have common := continueAfter pool rt (g := conjunction source mid true)
    (h := conjunction source mid false) (pc := 1) (next := 3) (op := source)
    {s with stack := [s.self]} 13 _ rfl rfl call
  have after :
      project (Flow.run (conjunction source mid true) (step pool rt) 14
        (some 1) {s with stack := [s.self]}) =
      project (Flow.run (conjunction source mid false) (step pool rt) 14
        (some 1) {s with stack := [s.self]}) := by
    apply common
    rintro ⟨stack, locals, self, world⟩ v st ⟨⟨old, hl⟩, hv⟩
    change locals = #[old] at hl
    change stack = [v] at st
    subst locals stack
    have eq := and_suffix pool rt source mid ⟨[], #[], self, world⟩ v hv
    exact congrArg (Trace.emit (Visible.event ⟨⟨"setlocal_WC_0", 0, [.word 3]⟩, [v], false⟩)) eq
  exact congrArg (Trace.emit (Visible.event ⟨ins "putself" 8, [], false⟩)) after

-- Match entire graphs, including every branch destination, event, operand and
-- call flag. The extra dup needs one more stack entry for the first two
-- patterns. Metadata slot 19 is MRI's stack_max.
deriving instance DecidableEq for Flow.Node

private def stackChange (a b : IBF.Frame) : Bool :=
  let m := a.metadata
  m[19]? == some 2 && decide ({a with metadata := m.setIfInBounds 19 1} = b)

private def methodId (g : Graph) (pc : Nat) : Option Nat := do
  let [.call m _ _ _] := (← g.lookup pc).label.operands | none
  return m

-- A pattern is only reported after the decoded graphs agree with both
-- templates. A match does not discharge the runtime premises in Ready.
inductive Rule where
  | literal (op : Label) (mid : Nat)
  | localGuard (mid : Nat)
  | nonfalse (source : Label) (mid : Nat)

def Rule.template : Rule → Bool → Graph
  | .literal p mid => literalCall p mid
  | .localGuard mid => guardedLocal mid
  | .nonfalse src mid => conjunction src mid

def Rule.name : Rule → String
  | .literal .. => "literal"
  | .localGuard .. => "local"
  | .nonfalse .. => "requires-nonfalse"

-- Each bound covers the entire longer acyclic graph, with spare steps.
def Rule.fuel : Rule → Nat
  | .literal .. => 13
  | .localGuard .. => 12
  | .nonfalse .. => 15

def Ready (s : State H) : Rule → Prop
  | .literal p _ => Produces (fun _ v => v ≠ .nil) (step pool rt p s).2
  | .localGuard _ => s.stack = [] ∧ ∃ v, s.locals = #[v]
  | .nonfalse src _ => s.stack = [] ∧
      Produces suitable (step pool rt src {s with stack := [s.self]}).2

abbrev Witness (g h : Graph) := {r : Rule // g = r.template true ∧ h = r.template false}

theorem matched {g h : Graph} (w : Witness g h) (s : State H) (ok : Ready pool rt s w.val) :
    entry pool rt g w.val.fuel s = entry pool rt h w.val.fuel s := by
  rcases w with ⟨r, rfl, rfl⟩
  cases r with
  | literal p mid => exact literal_entry pool rt p mid s ok
  | localGuard mid =>
    obtain ⟨st, v, loc⟩ := ok
    have eq := local_guard pool rt mid s v
    rw [← loc, ← st] at eq
    exact eq
  | nonfalse src mid =>
    obtain ⟨st, call⟩ := ok
    have eq := and_entry pool rt src mid s call
    simp only [← st] at eq
    exact eq

private def witness (g h : Graph) (r : Rule) : Option (Witness g h) :=
  if eq : g = r.template true ∧ h = r.template false then some ⟨r, eq⟩ else none

private def candidate (x y : IBF.Frame) (g h : Graph) : Option (Witness g h) := do
  if x = y then
    let src := (← g.lookup 1).label
    guard (src.opcode == "opt_send_without_block")
    let [.call _ _ 0 []] := src.operands | none
    return ← witness g h (.nonfalse src (← methodId g 13))
  guard (stackChange x y)
  let p := (← g.lookup 0).label
  if ["dupchilledstring", "dupstring", "duphash", "duparray"].contains p.opcode then
    return ← witness g h (.literal p (← methodId g 5))
  witness g h (.localGuard (← methodId g 9))

def classify (a b : IBF.Image) : Option String := do
  guard (a.pool = b.pool && a.records.length == b.records.length)
  let [(x,y)] := (a.records.zip b.records).filter fun (x,y) => decide (x ≠ y) | none
  guard (Images.supported x && Images.supported y)
  let g ← Linear.graph x
  let h ← Linear.graph y
  return (← candidate x.frame y.frame g h).val.name

private def image (path : String) : IO IBF.Image := do
  let some stamp := (path.splitOn ".").getLast?.bind String.toNat? | throw <| IO.userError "stamp"
  let input : IBF.Input := ⟨← IO.FS.readBinFile path, stamp⟩
  IO.ofExcept (IBF.parse {} input)

end Guards

def main (args : List String) : IO Unit := do
  for dir in args do
    let rows ← IO.FS.lines (dir ++ "/pairs")
    for line in rows do
      let [left, right] := line.splitOn " " | throw <| IO.userError "pair"
      let a ← Guards.image (dir ++ "/" ++ left)
      let b ← Guards.image (dir ++ "/" ++ right)
      IO.println ((Guards.classify a b).getD "-")
