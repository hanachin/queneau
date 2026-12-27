import BodyPathValues

/-! A value can reach a read through several stores, or reach a single
    store on several stack paths. The search proposes a finite set of
    program points. Every predecessor is checked again, including loop
    backedges. A missing input, call continuation or handler fails. -/
namespace Site.Exec.Stack.Lineage
open Flow Flow.Machine Local Origin

structure Node where
  pc : Nat
  cell : Cell
  allowed : Cases := {}
  deriving DecidableEq, Hashable, Repr

inductive Request where
  | protect (slot : Nat) (allowed : Cases)
  | input (pc slot : Nat) (allowed : Cases)
  | poll (pc depth : Nat)
  | operands (pc : Nat)
  | output (pc : Nat) (allowed : Cases) (provider : Binding.Provider)
  deriving DecidableEq

def Request.Holds {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (P : Value → Prop) : Request → Prop
  | .protect n g => Maintains a host i n (g.Only P)
  | .input pc n g => x = pc → Local.Has (g.Only P) s n
  | .poll _ d => Poll (host.vm i) d
  | .operands _ => Operands.Primitives a.pool (host.vm i)
  | .output _ g src => Binding.Provides a host s i (g.Only P) src

def Requires {H : Type} (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (P : Value → Prop) (rs : List Request) :=
  ∀ r ∈ rs, r.Holds a host s x i P

def singleton (pc : Nat) : Region := (∅ : Region).insert pc

def prior (b : Body) (node : Node) (op : Op) : Option Node := do
  let cell ← fromCell op.label node.cell
  return ⟨op.pc,cell,node.allowed.inter (restrict b op node.pc node.cell)⟩

def propose (b : Body) (seed : Node) : List Node := Id.run do
  let mut visited : Std.HashSet Node := ∅
  let mut nodes := []
  let mut todo := [seed]
  let depth := b.frame.metadata[19]?.getD 0
  let budget := 8 * (b.code.size+1) * (b.frame.locals.size+depth+1)
  for _ in [:min 65536 budget] do
    let h :: rest := todo | break
    todo := rest
    if visited.contains h then continue
    visited := visited.insert h
    nodes := h :: nodes
    for op in b.code do
      if incoming (singleton h.pc) op then
        if let some v := prior b h op then todo := v :: todo
  return nodes.reverse

def head (b : Body) (node : Node) : Option (List Request) := do
  guard (!resumeAt b (fun _ => true) node.pc)
  match node.cell with
  | .slot n =>
    if entry b node.pc then
      guard ((position (signature b) n).isSome || (!node.allowed.absent && initialized (signature b) n))
      return [.protect n node.allowed,.input node.pc n node.allowed]
    return [.protect n node.allowed]
  | .stack _ =>
    guard (!entry b node.pc)
    return []

def crossing (pc : Nat) (l : Label) : Cell → List Request
  | .slot _ => []
  | .stack d =>
    (if checked l then [.poll pc d] else []) ++
    (if (fromStack d l).isNone then [.operands pc] else [])

def link (a : Image) (i : Nat) (nodes : List Node) (node : Node) (op : Op) :
    Option (List Request) := do
  unless incoming (singleton node.pc) op do return []
  match prior (atIndex a i) node op with
  | some h =>
    guard (nodes.contains h)
    return crossing op.pc op.label node.cell
  | none =>
    guard (node.cell == .stack 0)
    let src ← Binding.source a i i op.pc op.label
    return [.output op.pc node.allowed src]

def check (a : Image) (i : Nat) (nodes : List Node) (node : Node) : Option (List Request) := do
  let b := atIndex a i
  let initial ← head b node
  return initial ++ (← Context.collect (link a i nodes node) b.code.toList)

def validate (a : Image) (root i : Nat) (seed : Node) (nodes : List Node) :
    Option (List Request) := do
  guard (root == i && directOnly a i && nodes.contains seed)
  guard ((atIndex a i).code.all fun op => decide (nextPC op ≤ (atIndex a i).size))
  Context.collect (check a i nodes) nodes

def inspect (a : Image) (root i n pc : Nat) :=
  let seed := Node.mk pc (.slot n) {}
  validate a root i seed (propose (atIndex a i) seed)

variable {a : Image} {root i x n pc : Nat} {H : Type} {host : Host H} {s t u : State H}
  {nodes : List Node} {node : Node} {op : Op} {P : Value → Prop} {rs : List Request} {k : Nat}

def Node.Holds (P : Value → Prop) (s : State H) (node : Node) :=
  Has (node.allowed.Only P) s node.cell

theorem transfer {prev : Node} (init : Started a (start i x s))
    (seen : At a host (start i x s) i op.pc t) (calls : Scope.Opaque a host)
    (frame : Frame a host i op.label (node.allowed.Only P) node.cell) (rel : prior (atIndex a i) node op = some prev)
    (go : (step a.pool (host.vm i) op.label t).2 = .take k u)
    (dest : (if k == 0 then op.dest.getD (nextPC op) else nextPC op) = node.pc)
    (known : prev.Holds P t) : node.Holds P u := by
  simp [prior,Option.bind_eq_some_iff] at rel
  obtain ⟨cell,fromOld,rfl⟩ := rel
  obtain ⟨v,read,fact⟩ := known
  apply transported fromOld frame go
  refine ⟨v,read,?_⟩
  exact fun used => fact (Cases.both used (onPath init seen calls fromOld read go dest))

theorem header (checked : head (atIndex a i) node = some rs)
    (data : Requires a host s x i P rs) :
    ¬resumeAt (atIndex a i) (fun _ => true) node.pc ∧
    (entry (atIndex a i) node.pc → x = node.pc → node.Holds P s) ∧
    ∀ j, node.cell = .slot j → Maintains a host i j (node.allowed.Only P) := by
  unfold head at checked
  cases cell : node.cell with
  | stack d =>
    simp [cell,guard,Option.bind_eq_some_iff] at checked
    exact ⟨by simp [checked.1],by simp [checked.2.1],by simp⟩
  | slot j =>
    by_cases yes : entry (atIndex a i) node.pc
    · simp [yes,cell,guard,Option.bind_eq_some_iff] at checked
      obtain ⟨h,_,rfl⟩ := checked
      refine ⟨by simp [h],?_,?_⟩
      · intro _ eq
        unfold Node.Holds
        rw [cell]
        exact data _ (List.mem_cons_of_mem _ List.mem_cons_self) eq
      · intro m high
        cases high
        exact data _ List.mem_cons_self
    · simp [yes,cell,guard,Option.bind_eq_some_iff] at checked
      obtain ⟨h,rfl⟩ := checked
      refine ⟨by simp [h],fun e => (yes e).elim,?_⟩
      intro m high
      cases high
      exact data _ List.mem_cons_self

private theorem frame (own : ∀ j, node.cell = .slot j → Maintains a host i j (node.allowed.Only P))
    (data : Requires a host s x i P (crossing op.pc op.label node.cell)) :
    Frame a host i op.label (node.allowed.Only P) node.cell := by
  cases e : node.cell with
  | slot j => exact own j e
  | stack d =>
    constructor
    · intro yes
      exact data (.poll op.pc d) (by simp [crossing,e,yes])
    · intro deeper
      exact data (.operands op.pc) (by simp [crossing,e,deeper])

def Before (nodes : List Node) (P : Value → Prop) (pc : Nat) (s : State H) :=
  ∀ prior ∈ nodes, prior.pc = pc → prior.Holds P s

theorem edge (init : Started a (start i x s)) (calls : Scope.Opaque a host)
    (found : fetch (atIndex a i) op.pc = some op)
    (seen : At a host (start i x s) i op.pc t)
    (ih : Before nodes P op.pc t)
    (go : (step a.pool (host.vm i) op.label t).2 = .take k u)
    (dest : (if k == 0 then op.dest.getD (nextPC op) else nextPC op) = node.pc)
    (own : ∀ j, node.cell = .slot j → Maintains a host i j (node.allowed.Only P))
    (ok : link a i nodes node op = some rs) (data : Requires a host s x i P rs) :
    node.Holds P u := by
  have hit : incoming (singleton node.pc) op := incoming_of_step go (by rw [dest]; simp [singleton])
  cases rel : prior (atIndex a i) node op with
  | some prev =>
    simp [link,hit,rel,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨mem,rfl⟩ := ok
    apply transfer init seen calls (frame own data) rel go dest
    apply ih prev mem
    simp [prior,Option.bind_eq_some_iff] at rel
    obtain ⟨_,_,rfl⟩ := rel
    rfl
  | none =>
    simp [link,hit,rel,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨cell,p,src,rfl⟩ := ok
    obtain ⟨v,rest,top,holds⟩ := Binding.provided src init calls
      (data _ List.mem_cons_self) t (by simp [found]) seen k u go
    exact ⟨v,by simp [cell,Cell.get,top],holds⟩

structure Valid (a : Image) (host : Host H) (s : State H) (x i : Nat)
    (P : Value → Prop) (nodes : List Node) (node : Node) : Prop where
  noResume : ¬ resumeAt (atIndex a i) (fun _ => true) node.pc
  entry : Origin.entry (atIndex a i) node.pc → x = node.pc → node.Holds P s
  preservedSlot : ∀ j, node.cell = .slot j → Maintains a host i j (node.allowed.Only P)
  links : ∀ op ∈ (atIndex a i).code.toList,
    ∃ ys, link a i nodes node op = some ys ∧ Requires a host s x i P ys

private theorem valid (ok : Context.collect (check a i nodes) nodes = some rs)
    (data : Requires a host s x i P rs) (mem : node ∈ nodes) :
    Valid a host s x i P nodes node := by
  obtain ⟨items,checked,inside⟩ := Context.contained ok mem
  simp [check,Option.bind_eq_some_iff] at checked
  obtain ⟨initial,first,steps,listed,rfl⟩ := checked
  obtain ⟨no,ready,slot⟩ := header first
    (show Requires a host s x i P initial from fun r h => data _ (inside r (List.mem_append_left _ h)))
  refine ⟨no,ready,slot,?_⟩
  intro op present
  obtain ⟨ys,cert,sub⟩ := Context.contained listed present
  exact ⟨ys,cert,fun r h => data _ (inside r (List.mem_append_right _ (sub r h)))⟩

theorem validated (cert : validate a root i node nodes = some rs)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i node.pc t)
    (calls : Scope.Opaque a host) (data : Requires a host s x i P rs) :
    node.Holds P t := by
  simp [validate,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨⟨rfl,only,seed⟩,_,checked⟩ := cert
  let invariantAt : Predicate H := fun j p state => j = root → Before nodes P p state
  suffices proof : Rules a host (start root x s) invariantAt from
    invariant init proof seen rfl node seed rfl
  constructor
  · intro j y state eq ent same v mem hit
    subst j
    simp [start] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact (valid checked data mem).entry (hit.symm ▸ ent) hit.symm
  · intro j y state _ resumed same v mem hit
    subst j
    rw [calls root,← hit] at resumed
    exact ((valid checked data mem).noResume resumed).elim
  · intro j h _ mem nz enters _ atRoot
    exact (no_handler only mem nz enters atRoot).elim
  · intro j y state op q dest _ _ _ route
    simp [calls j] at route
  · intro j y state op k next visited found _ ih go same v mem hit
    subst j
    have pos : op.pc = y := by simpa using Array.find?_some found
    subst y
    have good := valid checked data mem
    obtain ⟨items,gathered,values⟩ :=
      good.links op (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
    exact edge init calls found visited (ih rfl) go hit.symm good.preservedSlot gathered values

theorem resolved (cert : inspect a root i n pc = some rs)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (data : Requires a host s x i P rs) :
    Local.Has P t n := by
  obtain ⟨v,found,known⟩ := validated cert init seen calls data
  refine ⟨v,found,known ?_⟩
  cases v with
  | bool b => cases b <;> rfl
  | _ => rfl

end Site.Exec.Stack.Lineage
