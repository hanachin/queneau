import BodyProtocols

/-! One family of runtimes satisfying the alias protocol by construction.
    The heap and dispatch table may change during argument evaluation.
    Lookup gets the receiver and the key for *this* class. Invocation gets
    the selected implementation and positional arguments, never the name
    of the call site. Other instructions keep their original label. -/
namespace Site.Exec.Stack.Dispatch
open Flow Flow.Machine Site.Methods
variable {H : Type} {args : List String} {p : Pool}

private def tag : Kind → Nat
  | .integer => 0
  | .float => 1
  | .string => 2
  | .array => 3

-- Static references use exactly the IBF pool indices. A heap reference
-- reserves its low bits for its class and cannot alias a static literal.
def fresh (p : Pool) (k : Kind) (id : Nat) := Value.ref (p.size + (id * 4 + tag k))

def kind (p : Pool) (v : Value) : Option Kind :=
  match literalKind p v with
  | some k => some k
  | none => match v with
    | .ref i =>
      if i < p.size then none else match (i - p.size) % 4 with
      | 0 => some .integer
      | 1 => some .float
      | 2 => some .string
      | _ => some .array
    | _ => none

theorem fresh_kind (p : Pool) (k : Kind) (id : Nat) :
    kind p (fresh p k id) = some k := by
  have h : p[p.size + (id*4 + tag k)]? = none :=
    Array.getElem?_eq_none (by omega)
  simp only [kind,fresh,literalKind,h]
  cases k <;> simp [tag,Nat.add_mod]

-- On success an instruction may replace locals and the world. It only
-- gets to return its own outputs, in stack order. An exceptional result
-- keeps its whole state and can unwind into the enclosing handlers.
structure Output (H A : Type) where
  value : A
  locals : Array Value
  world : H

abbrev Answer (H A : Type) := Except (Result H) (Output H A)

structure Interface (H : Type) where
  lookup : H → Value → IBF.Literal → Nat
  invoke : Nat → Nat → State H → Answer H Value
  allocate : Pool → Kind → Label → State H → Answer H Nat
  other : Pool → Label → State H → Answer H (List Value)
  base : Runtime H

def resolve (args : List String) (p : Pool) (d : Interface H) (world : H)
    (v : Value) (name : IBF.Literal) :=
  let target := match kind p v with
    | some k => Site.NamePairs.key (pairs args k) name
    | none => name
  d.lookup world v target

private def one {A : Type} (f : A → Value) : Answer H A → Answer H (List Value)
  | .error e => .error e
  | .ok o => .ok ⟨[f o.value],o.locals,o.world⟩

private def emit (take give : Nat) (s : State H) :
    Answer H (List Value) → Except (Result H) (State H)
  | .error e => .error e
  | .ok o =>
    if take ≤ s.stack.length ∧ o.value.length = give then
      .ok ⟨o.value ++ s.stack.drop take,o.locals,s.self,o.world⟩
    else .error .invalid

private def action (args : List String) (p : Pool) (d : Interface H) (l : Label)
    (s : State H) : Answer H (List Value) :=
  match creates p l with
  | some k => one (fresh p k) (d.allocate p k l s)
  | none =>
    match l with
    | ⟨"send",_,[.call (i+1) 16 n [],.word 0]⟩ =>
      match s.stack[n]?,p[i]? with
      | some v,some name => one id (d.invoke (resolve args p d s.world v name) n s)
      | _,_ => .error .invalid
    | _ => d.other p l s

def runtime (args : List String) (d : Interface H) : Runtime H := {d.base with
  primitive := fun p l s =>
    match Operands.effect l with
    | some (take,give) => emit take give s (action args p d l s)
    | none => d.base.primitive p l s }

theorem effects (d : Interface H) : Operands.Primitives p (runtime args d) := by
  intro l take give size s t ok
  simp only [runtime,size] at ok
  unfold emit at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i test
      cases ok
      exact ⟨rfl,test.1,_,test.2,rfl⟩
    · contradiction

private theorem allocating {l : Label} {k : Kind} (h : creates p l = some k)
    (s : State H) (vm : Runtime H) :
    ∃ take, Operands.effect l = some (take,1) ∧
      (step p vm l s).2 = applyEffect (vm.primitive p l s) := by
  cases l
  simp only [creates] at h
  split at h <;> first | contradiction | exact ⟨0,rfl,rfl⟩ | exact ⟨_,rfl,rfl⟩

theorem builds (d : Interface H) (l : Label) (k : Kind) (s : State H) (j : Nat) (t : State H)
    (alloc : creates p l = some k) (go : (step p (runtime args d) l s).2 = .take j t) :
    ∃ v rest, t.stack = v :: rest ∧ v ≠ .nil ∧ kind p v = some k := by
  obtain ⟨take,size,ext⟩ := allocating alloc s (runtime args d)
  rw [ext] at go
  simp only [runtime,size,action,alloc] at go
  cases result : d.allocate p k l s with
  | error e => simp [result,one,emit,applyEffect] at go
  | ok o =>
    simp only [result,one,emit] at go
    split at go
    · cases go
      exact ⟨fresh p k o.value,_,rfl,(by intro h; cases h),fresh_kind p k o.value⟩
    · contradiction

theorem protocol (args : List String) (p : Pool) (d : Interface H) :
    Nonempty (Method.Protocol args p (runtime args d)) := by
  refine ⟨⟨fun k v => kind p v = some k,builds d,effects d,resolve args p d,
    fun id' n s => emit (n+1) 1 s (one id (d.invoke id' n s)),?_,?_⟩⟩
  · intro h v k eligible x y declared
    have eq : kind p v = some k := by
      rcases eligible with literal | heap
      · simp [kind,literal]
      · exact heap.2
    simp only [resolve,eq,Site.NamePairs.respects _ _ _ declared]
  · intro q valid s v name side found eligible sym
    have sz : Operands.effect (q.send side) = some (q.argc+1,1) := by
      simp [Operands.effect,Site.effect,Call.send,guard]
    simp only [runtime,sz,action]
    change emit _ _ _ (match s.stack[q.argc]?,p[q.index side]? with
      | some r,some key => one id (d.invoke (resolve args p d s.world r key) q.argc s)
      | _,_ => .error .invalid) = _
    rw [found,sym]


-- Calls inside expressions are primitive in this host. Handler ISeqs
-- still use the stack machine, with the caller's capture/restore policy.
def install (args : List String) (d : Nat → Interface H) (base : Host H) : Host H :=
  {base with vm := fun i => runtime args (d i),router := {}}

theorem conditions {a b : Image} {maps : Maps} {initial : Process H}
    {d : Nat → Interface H} {base : Host H} (linked : LinkedImage 131072 args a b maps) :
    Conditions args a maps (install args d base) initial := by
  intro _ i _ _ s log _ t mem _
  refine ⟨?_,unrestricted _⟩
  have valid := (linked.bodies i).permits mem
  obtain ⟨u,v,part⟩ := t
  cases part with
  | same | endPC | terminal => trivial
  | pick | decision | hoist => contradiction
  | guard => exact False.elim (by have h := valid.1; simp [Guard.allowed,Fallthrough.mode,Guard.conversionMode] at h)
  | law _ rule _ _ =>
    have mode : rule.mode = 131072 := by simpa [modes] using valid.1
    cases rule with
    | aliasRead target back =>
      cases target with
      | hashKey => simp [Rule.mode] at mode
      | globalRead => simp [Rule.mode,Globals.Read.mode,Globals.mode] at mode; split at mode <;> contradiction
      | method q =>
        obtain ⟨law⟩ := protocol args a.pool (d i)
        exact Method.applicable law (q := q) valid.2.1 s log
    | _ => simp [Rule.mode,Offsets.mode,Pieces.mode,OrderTest.mode,Exchange.mode] at mode
  | identity c _ _ =>
    have auth : c.permitted 131072 args a.pool := valid
    simp [Identity.Change.permitted,Identity.mode] at auth
  | skip c _ _ =>
    have auth : c.permitted 131072 args a.pool := valid
    simp [Fallthrough.Change.permitted,Fallthrough.mode,Guard.conversionMode] at auth
  | read c _ _ _ _ =>
    have auth : c.permitted 131072 args a.pool _ := valid
    simp [Reads.Change.permitted,Reads.mode] at auth
  | observed c _ _ =>
    have ok : c.permitted 131072 args a.pool := valid
    simp only [Predicate.Change.permitted,Bool.and_eq_true,List.all_eq_true] at ok
    constructor
    · intro op h
      have mode := (ok.2 op h).1.1
      cases op <;> contradiction
    · have source := ok.1
      cases eq : c.source with
      | any | literal => trivial
      | returned => simp [eq,Predicate.Source.permitted] at source

theorem binary {x y : IBF.Input} {count : Nat}
    (ok : verify 131072 args x y = .ok (some count)) :
    ∃ a b, Site.readPair args x y = .ok (some (a,b)) ∧
      ∀ {H : Type} (d : Nat → Interface H) (base : Host H) (i pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b (install args d base) (start i pc s) (start i pc' s) := by
  obtain ⟨a,b,l,linked,result⟩ := Stack.binary ok
  exact ⟨a,b,l,fun d base i pc pc' s entry =>
    result (install args d base) i pc pc' s entry (conditions linked)⟩

end Site.Exec.Stack.Dispatch
