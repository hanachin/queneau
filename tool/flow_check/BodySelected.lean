import BodyDestructureVM
import BodyBindings

/-! Push an element obligation back through arbitrary chains of
    splats and rest-array projections. Stop at the actual load,
    not method entry. A preceding shift can change what we read. -/
namespace Site.Exec.Stack.Unpack
open Flow Flow.Machine Local Origin

inductive Route where
  | read (slot event : Nat)
  | splat (id event : Nat) (source : Route)
  | rest (last : Label) (field : Field) (source : Route)
  deriving DecidableEq

def Route.last : Route → Label
  | .read n e => word "getlocal_WC_0" (n+3) e
  | .splat id e _ => word "splatarray" id e
  | .rest l _ _ => l

def Route.check (b : Body) (pc : Nat) (r : Route) : Bool :=
  preceding b (fun _ => true) [r.last] pc &&
    match r with
    | .read .. => true
    | .splat id e inner => inner.check b (previous pc (word "splatarray" id e))
    | .rest l f inner =>
      (select b (previous pc l) l == some f && f.form.restAt == some f.index) && inner.check b f.first

def search (b : Body) : Nat → Nat → Option Route
  | 0,_ => none
  | fuel+1,pc => do
    let l := (← before b pc).label
    let pos := previous pc l
    match l with
    | ⟨"getlocal_WC_0",e,[.word (n+3)]⟩ => return .read n e
    | ⟨"splatarray",e,[.word id]⟩ => return .splat id e (← search b fuel pos)
    | _ =>
      let r ← select b pos l
      guard (r.form.restAt == some r.index)
      return .rest l r (← search b fuel r.first)

def trace (b : Body) (pc : Nat) : Option Route := do
  let r ← search b b.code.size pc
  guard (r.check b pc)
  return r

def Route.readPC : Route → Nat → Nat
  | .read n e,pc => previous pc (word "getlocal_WC_0" (n+3) e)
  | .splat id e inner,pc => inner.readPC (previous pc (word "splatarray" id e))
  | .rest _ f inner,_ => inner.readPC f.first

def Route.slot : Route → Nat
  | .read n _ => n
  | .splat _ _ inner | .rest _ _ inner => inner.slot

def Route.view : Route → List Value → List Value
  | .read ..,xs => xs
  | .splat _ _ inner,xs => inner.view xs
  | .rest _ f inner,xs => Model.remainder f.form (inner.view xs)

variable {H : Type} {p : Pool} {vm : Runtime H} {arrays : Arrays H}
  {a : Image} {host : Host H} {i root pc n k x : Nat} {l : Label}
  {initial : Process H} {s t : State H} {r : Route} {f : Field}
  {property : Value → Prop}

def Splats (arrays : Arrays H) (p : Pool) (vm : Runtime H) (id e : Nat) :=
  ∀ s k t, (step p vm (word "splatarray" id e) s).2 = .take k t →
    ∀ xs, Input arrays s = some xs → Input arrays t = some xs

def Rests (arrays : Arrays H) (p : Pool) (vm : Runtime H) (d : Form) :=
  ∀ s k t, (step p vm d.op s).2 = .take k t → ∀ xs, Input arrays s = some xs →
    ∀ j, d.restAt = some j →
      ∃ v, t.stack[j]? = some v ∧ arrays t.world v = some (Model.remainder d xs)

def Route.Valid (arrays : Arrays H) (p : Pool) (vm : Runtime H) : Route → Prop
  | .read .. => True
  | .splat id e inner => Splats arrays p vm id e ∧ inner.Valid arrays p vm
  | .rest _ prev inner => Rests arrays p vm prev.form ∧ inner.Valid arrays p vm

def HasArray (arrays : Arrays H) (s : State H) (n : Nat) (xs : List Value) :=
  s.locals[n]?.bind (arrays s.world) = some xs

private theorem pulled {e : Nat} (go : (step p vm (word "getlocal_WC_0" (n+3) e) s).2 = .take k t) :
    Input arrays t = s.locals[n]?.bind (arrays s.world) := by
  cases eq : s.locals[n]? with
  | none => simp [step,word,Flow.Machine.advance,localSlot,eq] at go
  | some v =>
    simp [step,word,Flow.Machine.advance,localSlot,eq] at go
    obtain ⟨rfl,rfl⟩ := go
    rfl

private theorem residual (cert : select (atIndex a i) pc l = some f)
    (isRest : f.form.restAt = some f.index)
    (init : Started a initial) (calls : Scope.Opaque a host)
    (seen : At a host initial i pc s) (go : (step a.pool (host.vm i) l s).2 = .take k t)
    (op : Rests arrays a.pool (host.vm i) f.form) :
    ∃ u, At a host initial i f.first u ∧
      ∀ xs, Input arrays u = some xs → Input arrays t = some (Model.remainder f.form xs) := by
  simp [select,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨bound,_,real⟩ := cert
  rw [← calls i] at real
  obtain ⟨u,v,j,earlier,expanded,world,stack⟩ := recorded bound seen go (past init seen real)
  refine ⟨u,earlier,?_⟩
  intro xs input
  obtain ⟨w,look,arr⟩ := op _ _ _ expanded xs input _ isRest
  have hd := (stack 0).trans look
  simp only [Input,List.head?_eq_getElem?,hd,world,Option.bind_some]
  exact arr

-- On any arrival we really executed the recorded load. If that load
-- had the promised contents, derive the current array from them.
theorem backtrack (ok : r.check (atIndex a i) pc)
    (init : Started a initial) (calls : Scope.Opaque a host)
    (seen : At a host initial i pc s) (ops : r.Valid arrays a.pool (host.vm i)) :
    ∃ t, At a host initial i (r.readPC pc) t ∧
      ∀ xs, HasArray arrays t r.slot xs → Input arrays s = some (r.view xs) := by
  induction r generalizing pc s with
  | read n e =>
    have prev := (Bool.and_eq_true_iff.mp ok).1
    rw [← calls i] at prev
    cases past init seen prev with
    | step _ earlier go _ =>
      exact ⟨_,earlier,fun xs h => (pulled go).trans h⟩
  | splat id e inner ih =>
    obtain ⟨prev,deep⟩ := Bool.and_eq_true_iff.mp ok
    rw [← calls i] at prev
    cases past init seen prev with
    | step _ earlier go _ =>
      obtain ⟨u,source,agree⟩ := ih deep earlier ops.2
      exact ⟨u,source,fun xs h => ops.1 _ _ _ go _ (agree xs h)⟩
  | rest l f inner ih =>
    simp only [Route.check,Route.last,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨prev,⟨sel,field⟩,deep⟩ := ok
    rw [← calls i] at prev
    cases past init seen prev with
    | step _ earlier go _ =>
      obtain ⟨u,priorStep,apply⟩ := residual sel field init calls earlier go ops.1
      obtain ⟨v,source,agree⟩ := ih deep priorStep ops.2
      exact ⟨v,source,fun xs h => apply _ (agree xs h)⟩

def AtRead (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (arrays : Arrays H) (r : Route) (f : Field) (property : Value → Prop) :=
  ∀ t, At a host initial i (r.readPC f.first) t →
    ∃ xs, HasArray arrays t r.slot xs ∧ f.need property (r.view xs)

theorem from_read (cert : trace (atIndex a i) f.first = some r)
    (init : Started a initial) (calls : Scope.Opaque a host)
    (ops : r.Valid arrays a.pool (host.vm i))
    (start : AtRead a host initial i arrays r f property) :
    Applies a host initial i property f arrays := by
  intro u seen k t _ ys input
  simp [trace,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨v,visit,transfer⟩ := backtrack cert.2 init calls seen ops
  obtain ⟨xs,load,value⟩ := start v visit
  rw [transfer xs load] at input
  cases input
  exact value

theorem rest_only (isRest : f.form.restAt = some f.index)
    (refs : ∀ id, property (.ref id)) :
    Applies a host initial i property f arrays := by
  intro _ _ _ _ _ _ _ v eq
  simp [Form.output,isRest] at eq
  obtain ⟨id,rfl⟩ := eq
  exact refs id

namespace Model

variable {m : Store H} {base : Runtime H} {d : Form} {id e : Nat}

theorem splats (ok : Coherent m) :
    Splats m.arrays p (install m base) id e := by
  intro u j v moved xs input
  change applyEffect (splat m p id u) = Action.take j v at moved
  simp only [splat,input] at moved
  split at moved
  · cases moved; exact input
  · cases copy : m.allocate u.world xs with
    | error e => simp [copy,Except.map,applyEffect] at moved
    | ok pair =>
      obtain ⟨z,h⟩ := pair
      simp [copy,Except.map,applyEffect] at moved
      obtain ⟨rfl,rfl⟩ := moved
      exact ok _ _ _ _ copy
  · contradiction

private theorem rest_at {j : Nat} (rest : d.restAt = some j) (xs : List Value) (id : Nat) :
    d.flags ≤ 3 ∧ d.flags % 2 = 1 ∧ (layout d xs id)[j]? = some (.ref id) := by
  unfold Form.restAt at rest
  split at rest
  · cases rest
    rename_i flag
    simp [layout,beq_iff_eq.mp flag]
  · split at rest
    · cases rest
      rename_i flag
      simp [layout,beq_iff_eq.mp flag]
    · contradiction

theorem rests (ok : Coherent m) :
    Rests m.arrays p (install m base) d := by
  intro u j v moved xs input pos hit
  obtain ⟨bound,modulo,read⟩ := rest_at hit xs 0
  change applyEffect ((install m base).primitive p d.op u) = Action.take j v at moved
  have op : decode d.op = some d := by simp [decode,Form.op,bound]
  simp only [install,op,execute,input,extra,modulo,beq_self_eq_true,if_true] at moved
  cases alloc : m.allocate u.world (remainder d xs) with
  | error e => simp [alloc,Except.map,applyEffect] at moved
  | ok pair =>
    obtain ⟨z,h⟩ := pair
    simp [alloc,Except.map,applyEffect] at moved
    obtain ⟨rfl,rfl⟩ := moved
    have atZ := (rest_at hit xs z).2.2
    exact ⟨_,(List.getElem?_append_left (List.getElem?_eq_some_iff.mp atZ).choose).trans atZ,
      ok _ _ _ _ alloc⟩

theorem valid (ok : Coherent m) : r.Valid m.arrays p (install m base) := by
  induction r with
  | read => exact True.intro
  | splat _ _ _ ih => exact ⟨splats ok,ih⟩
  | rest _ _ _ ih => exact ⟨rests ok,ih⟩

-- This implication reduces the complete provider contract at any
-- entry, including rest-of-rest chains, to the selected element of
-- one array at the original getlocal.
theorem provides (ok : Coherent m) (useVM : host.vm i = install m base)
    (bound : f.form.flags ≤ 3) (cert : trace (atIndex a i) f.first = some r)
    (calls : Scope.Opaque a host)
    (input : ∀ pc, Started a (start root pc s) →
      AtRead a host (start root pc s) i m.arrays r f property) :
    Binding.Provides a host s i property (.field root f) := by
  refine ⟨m.arrays,?_,?_⟩
  · rw [useVM]
    exact expands m base bound
  · intro pos started
    exact from_read cert started calls (by rw [useVM]; exact valid ok) (input pos started)

theorem array_only (useVM : host.vm i = install m base)
    (bound : f.form.flags ≤ 3) (rest : f.form.restAt = some f.index)
    (refs : ∀ id, property (.ref id)) :
    Binding.Provides a host s i property (.field root f) := by
  refine ⟨m.arrays,?_,fun _ _ => rest_only rest refs⟩
  rw [useVM]
  exact expands m base bound

end Model

end Site.Exec.Stack.Unpack
