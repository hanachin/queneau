import experiments.FactoryVM
import BodyRequirements

/-! Exercise a mixed expression with one mutable heap. Pool references,
    the method argument and new strings have disjoint addresses.
    Keep the actual message bytes, allocation order and failures. -/
namespace MessageVM
open FactoryVM Flow Flow.Machine Site Site.Exec Site.Exec.Stack

abbrev Literals := Site.Pool

def read (p : Literals) (h : World) : Value → Option Bytes
  | .ref i => do
    if i < p.size then
      let lit ← p[i]?
      guard (lit.tag == 69)
      return lit.bytes.data.toList
    if i == p.size then return h.input
    h.heap[i-(p.size+1)]?
  | _ => none

def allocate (p : Literals) (bytes : Bytes) (s : S) : Text.Allocation World :=
  if s.world.fail == "allocate" then .raised (.ref 16) (note s "allocate")
  else .string (.ref (p.size+1+s.world.heap.size))
    {s with world := {s.world with heap := s.world.heap.push bytes}}

def memory (p : Literals) : Text.Strings World := ⟨read p,allocate p⟩

theorem input (p : Literals) : Strings.Ordinary (memory p) (.ref p.size) := by
  intro h
  simp [Strings.Readable,memory,read]

theorem frozen (p : Literals) : Text.Frozen (memory p) p := by
  intro l v a cert h
  unfold Text.constant at cert
  split at cert
  · rename_i e i
    simp [guard,Option.bind_eq_some_iff] at cert
    obtain ⟨valid,lit,entry,_,loaded,rfl,rfl⟩ := cert
    have tag : lit.tag = 69 := by
      simp [utf8,guard,entry,Option.bind_eq_some_iff] at valid
      exact valid.1
    have index := (Array.getElem?_eq_some_iff.mp entry).choose
    simp [literal,entry,tag] at loaded
    subst_vars
    have same : p[i] = lit := (Array.getElem?_eq_some_iff.mp entry).choose_spec
    simp [memory,read,index,same,tag,guard]
  · contradiction

def join (p : Literals) (n : Nat) (s : S) : Effect :=
  if n ≤ s.stack.length then
    match (s.stack.take n).reverse.mapM (read p s.world) with
    | some bs => Text.response (allocate p bs.flatten {s with stack := s.stack.drop n})
    | none => .error .invalid
  else .error .invalid

def stringify (p : Literals) (s : S) : Effect :=
  match s.stack with
  | v :: _ => if (read p s.world v).isSome then .ok s else .error .invalid
  | _ => .error .invalid

def choose (p : Literals) (s : S) : Effect :=
  match s.stack with
  | w :: _ :: rest =>
    if (read p s.world w).isSome then .ok {s with stack := w :: rest} else .error .invalid
  | _ => .error .invalid

def primitive (p : Literals) (l : Label) (s : S) : Effect :=
  if l = Text.convertTop then stringify p s
  else if l = plain "anytostring" then choose p s
  else if l = send "+" 1 then join p 2 s
  else match l with
    | ⟨"concatstrings",_,[.word n]⟩ => join p n s
    | _ => FactoryVM.primitive p l s

def vm : Runtime World := ⟨primitive,fun s => .ok s⟩
def host : Host World := {FactoryVM.host with vm := fun _ => vm}

theorem joins (p : Literals) (s : S) (vs : List Value) (bs : List Bytes)
    (success : vs.mapM (read p s.world) = some bs) :
    join p vs.length (Text.view s vs) = Text.response (allocate p bs.flatten s) := by
  have k : vs.reverse.length = vs.length := List.length_reverse
  have first : (vs.reverse ++ s.stack).take vs.length = vs.reverse := List.take_left' k
  have last : (vs.reverse ++ s.stack).drop vs.length = s.stack := List.drop_left' k
  simp [join,Text.view,first,last,success]

theorem protocol (p : Literals) : Text.Protocol (memory p) p vm := by
  constructor
  · intro s v a input
    change read p s.world v = some a at input
    refine ⟨v,?_,input⟩
    change stringify p (put s v) = _
    simp [stringify,put,input]
  · intro s v w b input
    change read p s.world w = some b at input
    change choose p (put (put s v) w) = _
    simp [choose,put,input]
  · intro s v w a b l r
    change read p s.world v = some a at l
    change read p s.world w = some b at r
    have h := joins p s [v,w] [a,b] (by simp [List.mapM_cons,l,r])
    change join p 2 (Text.view s [v,w]) = Text.response (allocate p (a++b) s)
    simpa using h
  · intro s vs bs ok
    exact joins p s vs bs ok

open Operands

theorem join_stack {p : Literals} {s t : S} {n : Nat} (go : join p n s = .ok t) :
    Delta n 1 s t := by
  unfold join at go
  split at go
  · rename_i count
    split at go
    · simp only [allocate] at go
      split at go
      · contradiction
      · cases go
        exact ⟨rfl,count,[_],rfl,rfl⟩
    · contradiction
  · contradiction

theorem primitives (p : Literals) : Primitives p vm := by
  intro l r w h s t go
  simp only [vm,primitive] at go
  split at go
  · subst l
    have eq : (1,1) = (r,w) := Option.some.inj h
    cases eq
    unfold stringify at go
    split at go
    · split at go
      · cases go
        simp [Delta, *]
        exact ⟨[_],rfl,rfl⟩
      · contradiction
    · contradiction
  · split at go
    · subst l
      have eq : (2,1) = (r,w) := Option.some.inj h
      cases eq
      unfold choose at go
      split at go
      · split at go
        · cases go
          simp [Delta, *]
          exact ⟨[_],rfl,rfl⟩
        · contradiction
      · contradiction
    · split at go
      · subst l
        have eq : (2,1) = (r,w) := Option.some.inj h
        cases eq
        exact join_stack go
      · split at go
        · simp [Operands.effect,Site.effect] at h
          obtain ⟨rfl,rfl⟩ := h
          exact join_stack go
        · exact FactoryVM.primitives p _ _ _ h _ _ go

theorem join_keeps (p : Literals) (n k : Nat) (s : S) :
    Local.Keeps k s (applyEffect (join p n s)) := by
  unfold join
  split
  · split
    · simp only [allocate]
      split <;> rfl
    · trivial
  · trivial

theorem private_slot (a : Image) (i k : Nat) : Local.Private a host i k := by
  constructor
  · intro l s
    change Local.Keeps k s (applyEffect (primitive a.pool l s))
    unfold primitive
    split
    · unfold stringify
      split <;> first | trivial | split <;> first | trivial | rfl
    · split
      · unfold choose
        split <;> first | trivial | split <;> first | trivial | rfl
      · split
        · exact join_keeps _ _ _ _
        · split
          · exact join_keeps _ _ _ _
          · exact FactoryVM.keeps _ _ _ _
  · intros; rfl
  · intros; contradiction
  · intros; rfl

theorem create (p : Literals) (args : List Value) (s : S) (small : args.length ≤ 1) :
    vm.primitive p (send "new" args.length) (Exceptions.operands s cls args) =
      Exceptions.build (construct cls args s) := by
  rcases args with _ | ⟨v,_ | rest⟩
  · rfl
  · rfl
  · simp at small

theorem direct (p : Literals) (args : List Value) (s : S) (small : args.length ≤ 1) :
    vm.primitive p (send "raise" (args.length+1) 20) (Exceptions.operands s cls args) =
      Exceptions.throwPrepared deliverTo (construct cls args s) := by
  rcases args with _ | ⟨v,_ | rest⟩
  · rfl
  · rfl
  · simp at small

def registry (args : List String) (a : Image) (i : Nat) : Exceptions.Registry args a host i where
  primitives := primitives _
  protocol :=
    { isClass := (FactoryVM.protocol a.pool).isClass
      isInstance := (FactoryVM.protocol a.pool).isInstance
      make := construct
      sendException := deliverTo
      create := by rintro _ vs s rfl small _; exact create _ vs s small
      classRaise := by rintro _ vs s rfl small _; exact direct _ vs s small
      created := (FactoryVM.protocol a.pool).created
      instanceRaise := by rintro _ t rfl _; rfl }
  resolves := by
    intro l name path _ s t k v go stack
    unfold pathName at path
    split at path
    · rename_i e id
      exact FactoryVM.resolve (p := a.pool) (i := id) (e := e) go stack
    · contradiction

abbrev Demand := Exceptions.Location ⊕ Context.TextInput ⊕ Context.NumberInput ⊕ Option Contracts.Need

def allowed : Demand → Bool
  | .inl _ => true
  | .inr (.inl ⟨.slot 0 (.argument 0),none,none⟩) => true
  | _ => false

def laws := ["exception-construction","exception:Problem","string-concatenation","string:arg"]

theorem claimed (a : Image) (s : S) (arg : s.locals[0]? = some (.ref a.pool.size))
    (i : Nat) (r : Demand) (yes : allowed r) : Context.values.requires laws a host s i r := by
  unfold allowed at yes
  split at yes
  · exact ⟨registry laws a i⟩
  · exact ⟨memory a.pool,⟨protocol _,frozen _,primitives _⟩,trivial,
      ⟨private_slot a i 0,_,arg,input a.pool⟩,trivial⟩
  · contradiction

def certify (a b : Image) (i : Nat) : Bool :=
  (Context.values.analyze laws a (plans 4096 laws a b) i).any fun items =>
    items.any (fun c => c.demand.isLeft) && items.any (fun c => c.demand.isRight) &&
      items.all (fun c => allowed c.demand)

theorem certified {left right : IBF.Input} {count : Nat}
    (ok : Site.Exec.verify 4096 laws left right = .ok (some count)) :
    ∃ a b, Site.readFor laws left = .ok (some a) ∧ Site.readFor laws right = .ok (some b) ∧
      ∀ i, certify a b i → ∀ (s : S), s.locals[0]? = some (.ref a.pool.size) →
        Agreement a b host (start i 0 s) (start i 0 s) := by
  obtain ⟨a,b,l,r,proof⟩ := Context.values.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro i cert s arg
  unfold certify at cert
  cases found : Context.values.analyze laws a (plans 4096 laws a b) i with
  | none => rw [found] at cert; contradiction
  | some items =>
    rw [found] at cert
    simp [List.all_eq_true] at cert
    exact proof i items found host 0 0 s (.inl ⟨rfl,rfl⟩) (fun _ => rfl)
      (fun c mem => claimed a s arg c.index c.demand (cert.2 c mem))

def sample (a : Image) (i : Nat) (arg : Bytes) (mode : String) : Option (List String × Bytes) := do
  let init : S := ⟨[],#[.ref a.pool.size],.ref 20,{ fail := mode, input := arg }⟩
  let ⟨_,[],⟨.done (.raised v s),_⟩⟩ := Stack.run a host 80 (start i 0 init) | none
  if mode == "allocate" then
    guard (v == .ref 16 && s.world.heap.isEmpty && s.world.initialized.isEmpty &&
      s.world.log == ["lookup","allocate"])
    return (s.world.log,[])
  let trace := s.world.log ++ [← FactoryVM.name v]
  if mode == "lookup" then
    guard (s.world.heap.isEmpty && s.world.initialized.isEmpty)
    return (trace,[])
  let [message] := s.world.initialized | none
  let bytes ← read a.pool s.world message
  guard (message == .ref (a.pool.size+1) && s.world.heap == #[bytes])
  return (trace,bytes)

end MessageVM
