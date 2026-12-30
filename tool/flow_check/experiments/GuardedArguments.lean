import GuardedNumbers

/-! A method can start by asking a required positional parameter for
    the value that it subsequently tests. Tie the zero-argument send
    to its actual receiver before any other instruction can run. -/
namespace GuardedNumbers.Argument
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

structure Call where
  slot : Nat
  event : Nat
  argument : Nat
  deriving DecidableEq

def Call.load (c : Call) := word "getlocal_WC_0" (c.slot+3) c.event

-- The method is decoded from this image, including names outside
-- the static pool of built-in operators.
def subject (pool : Machine.Pool) : Label → Option String
  | ⟨"send",_,[.call (n+1) 16 0 [],.word 0]⟩ => sym pool n
  | _ => none

def Call.Valid (c : Call) (a : Image) (i : Nat) (q : Demand) (method : String) : Prop :=
  let b := atIndex a i
  Local.ordinal (signature b) c.slot = some c.argument ∧
  Local.directOnly a i ∧ ¬resumeAt b (fun _ => true) 0 ∧
  b.code.toList.all (fun op => !reaches op 0) ∧
  q.store.fromPC = 2 ∧
  preceding b (fun _ => true) [c.load] q.store.fromPC ∧
  (fetch b q.store.fromPC).map Op.label = some q.store.source ∧
  subject a.pool q.store.source = some method ∧ b.frame.metadata[0]? = some 1

instance (c : Call) (a : Image) (i : Nat) (q : Demand) (method : String) :
    Decidable (c.Valid a i q method) := by
  unfold Call.Valid
  dsimp only
  infer_instance

def inspect (a b : Image) (i : Nat) (q : Demand) (method : String) : Option Call := do
  let some ⟨⟨"getlocal_WC_0",e,[.word (n+3)]⟩,_,none⟩ := fetch (atIndex a i) 0 | none
  let arg ← Local.ordinal (signature (atIndex a i)) n
  let c : Call := ⟨n,e,arg⟩
  if c.Valid a i q method ∧ c.Valid b i q method then some c else none

variable {H : Type} {a b : Image} {host : Host H} {initial : Process H} {i x : Nat}
  {s t : State H} {q : Demand} {c : Call} {method : String}

theorem checked (ok : inspect a b i q method = some c) :
    c.Valid a i q method ∧ c.Valid b i q method := by
  unfold inspect at ok
  dsimp at ok
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,proof,rfl⟩ := ok
  exact proof

theorem at_zero (valid : c.Valid a i q method)
    (init : Started a initial) (calls : Scope.Opaque a host) (seen : At a host initial i 0 s) :
    initial = start i 0 s := by
  obtain ⟨_,only,no,edges,_⟩ := valid
  rw [← calls i] at no
  refine invariant (P := fun j pc t => j = i → pc = 0 → initial = start i 0 t)
    init ?_ seen rfl rfl
  constructor
  · rintro j pc u eq _ rfl rfl
    exact eq
  · rintro j pc u _ back rfl rfl
    exact (no back).elim
  · rintro j h _ mem pos enters u same _
    exact (Local.no_handler only mem pos enters same).elim
  · intro j pc u op req k _ _ _ denied
    simp [calls j] at denied
  · intro j pc u op k v _ found _ _ _ same hit
    subst j
    have impossible := List.all_eq_true.mp edges op
      (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
    have edge : reaches op 0 := by
      by_cases zero : k = 0 <;> cases dest : op.dest <;> simp [nextPC,dest,zero] at hit
      simp [reaches,dest,hit]
    simp [edge] at impossible

theorem actual (ok : inspect a b i q method = some c)
    (init : Started a (start q.root x s)) (calls : Scope.Opaque a host)
    (visit : At a host (start q.root x s) i q.store.fromPC t) :
    q.root = i ∧ x = 0 ∧ ∃ z, s.locals[c.slot]? = some z ∧
      t = {s with stack := z :: s.stack} := by
  have valid := (checked ok).1
  obtain ⟨_,_,_,_,pos,path,_⟩ := valid
  have pc : previous q.store.fromPC c.load = 0 := by rw [pos]; rfl
  rw [← calls i] at path
  cases past init visit path with
  | step _ seen read _ =>
    rw [pc] at seen
    have eq := at_zero (checked ok).1 init calls seen
    simp [start] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    change localSlot true (c.slot+3) s = _ at read
    simp [localSlot,show ¬ c.slot+3 < 3 by omega] at read
    split at read
    · contradiction
    rename_i v slot
    simp only [Action.take.injEq] at read
    exact ⟨rfl,rfl,v,slot,read.2.symm⟩

-- On calls made through the binder, the entry slot really is this
-- argument. This is separate from a host's promise about its class.
theorem bound {d : Router H} {xs : List Value} {w : H} {pos : Nat}
    (ok : inspect a b i q method = some c)
    (made : bindMethod d (signature (atIndex a i)) xs w = some (pos,s.locals,s.world))
    (init : Started a (start q.root x s)) (calls : Scope.Opaque a host)
    (visit : At a host (start q.root x s) i q.store.fromPC t) :
    ∃ z, xs[c.argument]? = some z ∧ t = {s with stack := z :: s.stack} := by
  obtain ⟨_,_,z,slot,state⟩ := actual ok init calls visit
  exact ⟨z,(Local.method_slot (checked ok).1.1 made).symm.trans slot,state⟩

-- The call site may use a different router. The callee theorem
-- treats sends as opaque and does not guess dynamic dispatch.
theorem prepared {caller : Host H} {req : Request H}
    {j : Nat} {l : Label} {u : State H}
    (ok : inspect a b req.target q method = some c)
    (made : prepare caller.router a.pool (signatures a) j l u = some req)
    (init : Started a (start q.root x req.callee)) (calls : Scope.Opaque a host)
    (visit : At a host (start q.root x req.callee) req.target q.store.fromPC t) :
    ∃ z, (Local.values l u)[c.argument]? = some z ∧
      t = {req.callee with stack := z :: req.callee.stack} := by
  exact bound ok (Local.supplied_args made).2 init calls visit

def Returns (a : Image) (host : Host H) (s : State H) (i : Nat) (c : Call) (source : Label) :=
  ∀ z, s.locals[c.slot]? = some z → ∀ k v,
    (step a.pool (host.vm i) source {s with stack := z :: s.stack}).2 = .take k v →
    ∃ w tail, v.stack = w :: tail ∧ optionalInt w

-- An optional-integer contract at this exact argument and in the
-- world after binding implies the callee-side requirement.
theorem from_call {caller : Host H} {req : Request H}
    {j : Nat} {l : Label} {u : State H}
    (ok : inspect a b req.target q method = some c)
    (made : prepare caller.router a.pool (signatures a) j l u = some req)
    (typed : ∀ z, (Local.values l u)[c.argument]? = some z → ∀ k v,
      (step a.pool (host.vm req.target) q.store.source
        {req.callee with stack := z :: req.callee.stack}).2 = .take k v →
      ∃ w tail, v.stack = w :: tail ∧ optionalInt w) :
    Returns a host req.callee req.target c q.store.source := by
  intro z slot
  have same := Local.method_slot (checked ok).1.1 (Local.supplied_args made).2
  exact typed z (same.symm.trans slot)

theorem sufficient {domain : Nat → Prop}
    (ok : inspect a b i q method = some c)
    (init : Started a (start q.root x s)) (calls : Scope.Opaque a host)
    (privacy : Local.Private a host i q.slot)
    (ops : Source.Standard a.pool (host.vm i) domain false q.test)
    (typed : Returns a host s i c q.store.source) :
    needs a host s x i q := by
  apply nullable privacy ops
  intro u _ visit k v sent
  obtain ⟨_,_,z,slot,state⟩ := actual ok init calls visit
  change (step a.pool (host.vm i) q.store.source u).2 = _ at sent
  rw [state] at sent
  exact typed z slot k v sent

-- Require the selected ordinal. Two reads with the same method name
-- on different positional arguments do not share the certificate.
def select (b : Image) (method : String) (arg : Nat) (a : Image) (root i pc : Nat)
    (part : Part) : Option (Demand × Call) := do
  let q ← GuardedNumbers.inspect b a root i pc part
  let c ← inspect a b i q method
  guard (c.argument = arg)
  return (q,c)

theorem selected {arg root pc : Nat} {part : Part}
    (ok : select b method arg a root i pc part = some (q,c)) :
    GuardedNumbers.inspect b a root i pc part = some q ∧
    inspect a b i q method = some c ∧ c.argument = arg := by
  simp [select,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,read,_,test,bound,rfl,rfl⟩ := ok
  exact ⟨read,test,bound⟩

def scheme (b : Image) (method : String) (arg : Nat) : Context.Scheme (Demand × Call) where
  inspect _ := select b method arg
  requires _ a host s _ i claim := Local.Private a host i claim.1.slot ∧
    (∃ domain, Source.Standard a.pool (host.vm i) domain false claim.1.test) ∧
    Returns a host s i claim.2 claim.1.store.source
  sound := by
    intro W _ a root i pc part p host s t x ok init seen calls given log
    obtain ⟨read,call,_⟩ := selected (q := p.1) (c := p.2) ok
    obtain ⟨privacy,⟨_,ops⟩,typed⟩ := given
    exact GuardedNumbers.sound read init seen calls
      (sufficient call (by rw [(GuardedNumbers.checked read).1]; exact init) calls privacy ops typed) log

theorem file {left right : IBF.Input} {rows : Context.Rows (Demand × Call)} {arg : Nat}
    {args : List String}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (ok : (scheme b method arg).audit 128 args left right = .ok (some rows)) :
    (∃ count, Site.Exec.verify 128 args left right = .ok (some count)) ∧
    rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
    ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
      ∀ {W : Type} (host : Host W) (x y : Nat) (s : State W),
      ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
      Scope.Opaque a host → (scheme b method arg).Holds args a host s x cs →
      Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨_,_,n,eq,cert,ls,rs,all⟩ := (scheme b method arg).file ok
  rw [pair] at eq
  cases eq
  exact ⟨⟨n,cert⟩,ls,rs,all⟩

#print axioms selected
#print axioms scheme
#print axioms file
#print axioms checked
#print axioms at_zero
#print axioms actual
#print axioms bound
#print axioms prepared
#print axioms from_call
#print axioms sufficient

end GuardedNumbers.Argument
