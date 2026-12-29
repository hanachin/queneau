import FrameParent
import LocalStates
import BodyParameters

/-! A declaration names one block formal in one compiled file. Resolve
    the target on each side. Names are never runtime dispatch evidence.
    In particular, a matching send does not tell us what it will yield. -/
namespace Site.Exec.Stack.NumberScope
open Flow Flow.Machine Origin

structure Key where
  path : String
  method : String
  receiver : String
  selector : String
  position : Nat
  name : String
  deriving DecidableEq

def Key.term (k : Key) : String :=
  s!"block-number:{k.path}:{k.method}:{k.receiver}.{k.selector}:{k.position+1}:{k.name}"

def parse (text : String) : Option Key := do
  let ["block-number",path,method,call,pos,name] := text.splitOn ":" | none
  let [receiver,selector] := call.splitOn "." | none
  let some (arg+1) := pos.toNat? | none
  let k := Key.mk path method receiver selector arg name
  guard (k.term == text)
  return k

-- The body path and method identifier are references into the IBF
-- literal table. Do not use the displayed "block in ..." string.
def file (a : Image) (b : Body) : Option String := do
  let lit ← a.pool[← b.frame.metadata[7]?]?
  guard (lit.tag == 69 && lit.fields == #[1,1])
  String.fromUTF8? lit.bytes

def identifier (a : Image) (b : Body) : Option String := do
  guard (b.frame.metadata[0]? == some 1)
  sym a.pool (← b.frame.metadata[9]?)

def definitions (a : Image) (k : Key) :=
  (List.range a.bodies.size).filter fun i =>
    let b := atIndex a i
    identifier a b == some k.method && file a b == some k.path

def receiverRead (a : Image) (p : Body) (pc : Nat) : Option (String × Nat) := do
  let some ⟨l,u,none⟩ := fetch p (pc-2) | none
  let ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ := l | none
  guard (u+2 == pc && preceding p (fun _ => true) [l] pc)
  return (← producer a.pool p l,n)

def target (a : Image) (p : Body) (op : Op) : Option (String × String × Nat × Nat) := do
  let ⟨"send",_,[.call (id+1) 0 0 [],.word (child+1)]⟩ := op.label | none
  let (receiver,n) ← receiverRead a p op.pc
  return (receiver,← sym a.pool id,n,child)

-- Count the literal-block sends of this selector independently of the
-- argument names, arity, eligibility of the receiver, or any edits.
def calls (a : Image) (p : Body) (selector : String) :=
  p.code.toList.filterMap fun op => do
    let ⟨"send",_,[.call (id+1) ..,.word (child+1)]⟩ := op.label | none
    guard (sym a.pool id == some selector)
    return (op.pc,child)

def references (a : Image) (i : Nat) :=
  (List.range a.bodies.size).flatMap fun j =>
    ((atIndex a j).code.toList.filter (Frames.Parent.creates i)).map fun op => (j,op.pc)

-- Also check descendants. A store in a nested block is not a WC_0
-- assignment in the defining frame. Treat an outer write at any depth
-- to the same slot conservatively. Do not assume that a Binding, external
-- callback or interrupt could be ruled out by this check.
def writesOuter (n : Nat) (op : Op) : Bool :=
  match op.label with
  | ⟨"setlocal_WC_1",_,[.word k]⟩ | ⟨"setlocal",_,[.word k,.word (_+1)]⟩ => k == n+3
  | _ => false

def closed (a : Image) (i n : Nat) : Bool :=
  !Reassignment.dynamic a && !a.invokes "local_variable_set" &&
    (List.range a.bodies.size).all fun j =>
      (Blocks.parent a j).all (· < j) &&
        (j == i || !Blocks.under a i j || !(atIndex a j).code.any (writesOuter n))

structure Address where
  key : Key
  parent : Nat
  receiverSlot : Nat
  before : Nat
  after : Nat
  deriving DecidableEq

def Target (a : Image) (i n pc : Nat) (w : Address) : Prop :=
  let b := atIndex a i
  let p := atIndex a w.parent
  let k := w.key
  Frames.Parent.owns a i w.parent = true ∧
    file a b = some k.path ∧ definitions a k = [w.parent] ∧
    calls a p k.selector = [(pc,i)] ∧ references a i = [(w.parent,pc)] ∧
    (fetch p pc).bind (target a p) = some (k.receiver,k.selector,w.receiverSlot,i) ∧
    Local.parameter a i n = some k.position ∧
    producer a.pool b (word "getlocal_WC_0" (n+3)) = some k.name ∧
    (signature b).1 = #[2,if (signature b).1[3]? == some 1 then 129 else 1,
      kcount b,kcount b,0,0,0] ∧
    Reassignment.flag b k.position = some 1 ∧ closed a i n = true
where
  kcount (b : Body) := b.frame.metadata[3]?.getD 0

instance (a : Image) (i n pc : Nat) (w : Address) : Decidable (Target a i n pc w) := by
  unfold Target
  infer_instance

def Valid (args : List String) (a b : Image) (i n : Nat) (w : Address) : Prop :=
  (w.key.term ∈ args ∧ parse w.key.term = some w.key) ∧
    Target a i n w.before w ∧ Target b i n w.after w

instance (args : List String) (a b : Image) (i n : Nat) (w : Address) :
    Decidable (Valid args a b i n w) := by
  unfold Valid
  infer_instance

private def suggest (a b : Image) (i : Nat) (k : Key) : Option Address := do
  let owner ← Blocks.parent a i
  let p := atIndex a owner
  let [(x,_)] := calls a p k.selector | none
  let [(y,_)] := calls b (atIndex b owner) k.selector | none
  let (_,_,n,_) ← target a p (← fetch p x)
  return ⟨k,owner,n,x,y⟩

def find (args : List String) (a b : Image) (i n : Nat) : Option Address :=
  args.findSome? fun text => do
    let w ← suggest a b i (← parse text)
    guard (decide (Valid args a b i n w))
    return w

variable {args : List String} {a b : Image} {i n pc : Nat} {w : Address}

theorem checked (ok : find args a b i n = some w) : Valid args a b i n w := by
  unfold find at ok
  obtain ⟨term,_,got⟩ := List.exists_of_findSome?_eq_some ok
  simp [guard,Option.bind_eq_some_iff] at got
  obtain ⟨_,_,_,good⟩ := got
  exact good

theorem formal (ok : Target a i n pc w) : Local.parameter a i n = some w.key.position :=
  ok.2.2.2.2.2.2.1

theorem unique {j k otherPC : Nat} {other : Address}
    (left : Target a i n pc w) (right : Target a j k otherPC other)
    (same : w.key = other.key) : i = j ∧ n = k ∧ pc = otherPC := by
  have owner := left.2.2.1
  rw [same,right.2.2.1] at owner
  have eq := left.2.2.2.1
  rw [same,(List.cons.inj owner.symm).1,right.2.2.2.1] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.cons.inj eq.symm).1
  have h := formal left
  rw [same] at h
  have g := formal right
  simp [Local.parameter,Option.bind_eq_some_iff,guard] at h g
  obtain ⟨h,_⟩ := h
  obtain ⟨g,_⟩ := g
  simp only [Local.ordinal] at h g
  split at h <;> try contradiction
  rename_i _ _ _ _ _ _ _ sig
  rw [sig] at g
  simp [Option.bind_eq_some_iff,guard] at h g
  refine ⟨rfl,?_,rfl⟩
  omega

-- Even across separate invocations of the resolver the same declaration
-- text identifies just one slot and one parent call in each image.
theorem exclusive {j k : Nat} {other : Address}
    (left : Valid args a b i n w) (right : Valid args a b j k other)
    (same : w.key.term = other.key.term) :
    i = j ∧ n = k ∧ w.before = other.before ∧ w.after = other.after := by
  have h := left.1.2
  rw [same,right.1.2] at h
  have eq := (Option.some.inj h).symm
  obtain ⟨rfl,rfl,pc⟩ := unique left.2.1 right.2.1 eq
  exact ⟨rfl,rfl,pc,(unique left.2.2 right.2.2 eq).2.2⟩

-- Every invocation must satisfy the user's assertion, including the
-- second and later ones. No transfer of a fact between invocations.
theorem slot {H : Type} {host : Host H} {initial : Process H} {s : State H}
    {domain : Nat → Prop} {atPC : Nat}
    (site : Target a i n pc w) (start : Started a initial)
    (given : Local.Supplied a host initial i n w.key.position domain)
    (seen : At a host initial i atPC s) : Source.Slot domain s n :=
  Local.slot (formal site) start given seen

end Site.Exec.Stack.NumberScope
