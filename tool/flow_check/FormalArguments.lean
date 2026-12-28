import ScopedCall

/-! Conditions on a retained call with actual arguments. Only direct
    reads of required method parameters in the original order qualify.
    Check both sides independently in the IBF. No RBS enters the VM. -/
namespace Flow.Scoped.Forward
open Machine Contracts

-- Reached only follows single-successor instructions. Check the reverse
-- direction as well, so there is no alternate predecessor of a read.
def prior (g : Graph) (pc : Nat) (prev : Option Nat) : Bool :=
  g.all fun row => row.2.edges != [pc] || some row.1 == prev

variable {g : Graph} {pc i : Nat} {p : Pool} {H : Type} {rt : Runtime H}
  {start s : State H} {prev : Option Nat}

theorem predecessor {op : Label} (ok : prior g pc prev)
    (edge : g.lookup i = some ⟨op,[pc]⟩) : some i = prev := by
  have mem : (i,Node.mk op [pc]) ∈ g := by
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp edge
    simp [eq]
  simpa using List.all_eq_true.mp ok _ mem

theorem first (ok : prior g 0 none) (path : Reached p g rt start 0 s) : s = start := by
  cases path with
  | entry => rfl
  | next _ edge _ => cases predecessor ok edge

theorem last {l : Label} (ok : prior g pc (some i)) (pos : 0 < pc)
    (edge : g.lookup i = some ⟨l,[pc]⟩) (path : Reached p g rt start pc s) :
    ∃ t, Reached p g rt start i t ∧ (step p rt l t).2 = .take 0 s := by
  cases path with
  | entry => omega
  | next rest lookup stepOk =>
    cases Option.some.inj (predecessor ok lookup)
    rw [edge] at lookup
    cases lookup
    exact ⟨_,rest,stepOk⟩

-- Slots are listed from the top of the stack, in reverse source order.
inductive Pushes (g : Graph) : Nat → List Nat → Prop where
  | receiver {event dst} : prior g 0 none → prior g dst (some 0) → 0 < dst →
      g.lookup 0 = some ⟨⟨"putself",event,[]⟩,[dst]⟩ → Pushes g dst []
  | read {atPc event dst slot slots} : Pushes g atPc slots →
      prior g dst (some atPc) → 0 < dst →
      g.lookup atPc = some ⟨⟨"getlocal_WC_0",event,[.word (slot+3)]⟩,[dst]⟩ →
      Pushes g dst (slot::slots)

theorem read_ok {slot event : Nat} {t : State H}
    (go : (step p rt ⟨"getlocal_WC_0",event,[.word (slot+3)]⟩ t).2 = .take 0 s) :
    ∃ v, t.locals[slot]? = some v ∧ s = {t with stack := v :: t.stack} := by
  change localSlot true (slot+3) t = _ at go
  simp only [localSlot,show ¬ slot+3 < 3 by omega, if_false, Nat.add_sub_cancel] at go
  cases h : t.locals[slot]? with
  | none => simp [h] at go
  | some v =>
    simp [h] at go
    exact ⟨v,rfl,go.symm⟩

theorem actual {slots : List Nat} (reads : Pushes g pc slots)
    (path : Reached p g rt start pc s) :
    ∃ values, slots.mapM (fun i => start.locals[i]?) = some values ∧
      s = {start with stack := values ++ start.self :: start.stack} := by
  induction reads generalizing s with
  | receiver noBack only pos edge =>
    obtain ⟨t,before,go⟩ := last only pos edge path
    cases first noBack before
    refine ⟨[],rfl,?_⟩
    change Action.take 0 {start with stack := start.self :: start.stack} = (Action.take 0 s : Move H) at go
    cases go
    rfl
  | read _ only pos edge ih =>
    obtain ⟨t,before,go⟩ := last only pos edge path
    obtain ⟨values,seen,rfl⟩ := ih before
    obtain ⟨v,found,rfl⟩ := read_ok go
    refine ⟨v::values,?_,rfl⟩
    simp [List.mapM_cons,found,seen]

def push (g : Graph) : (slots : List Nat) → Option {j // Pushes g j slots}
  | [] => do
    match edge : g.lookup 0 with
    | some ⟨⟨"putself",_,[]⟩,[j]⟩ =>
      if ok : prior g 0 none ∧ prior g j (some 0) ∧ 0 < j then
        return ⟨j,.receiver ok.1 ok.2.1 ok.2.2 edge⟩
      none
    | _ => none
  | i::rest => do
    let ⟨k,done⟩ ← push g rest
    match edge : g.lookup k with
    | some ⟨⟨"getlocal_WC_0",_,[.word n]⟩,[j]⟩ =>
      if ok : prior g j (some k) ∧ 0 < j ∧ n = i+3 then
        return ⟨j,.read done ok.1 ok.2.1 (by rw [← ok.2.2]; exact edge)⟩
      none
    | _ => none

-- A site describes both the caller reads and the destination declaration
-- in the same top-level class. rootBefore/rootAfter are Prism node IDs.
structure Layout where
  owner : String
  klass : Nat
  caller : String
  inputs : List String
  inputKeywords : List String
  slots : List Nat
  definition : Nat
  parameters : List String
  blockParameter? : Option String
  deriving DecidableEq

structure Binding extends Layout where
  rootBefore : Nat
  rootAfter : Nat
  blockBefore? : Option Nat
  blockAfter? : Option Nat
  deriving DecidableEq

def blockRoot (a : IBF.Raw) (c : Call) : Option Nat := do
  let child ← c.block?
  return (← a.nodes[child]?).root

def methodRef (op : _root_.Site.Op) : Option (Nat × Nat) := do
  let ⟨"definemethod",_,[.word name,.word (index+1)]⟩ := op.label | none
  return (name,index)

def classRef (op : _root_.Site.Op) : Option (Nat × Nat) := do
  let ⟨"defineclass",_,[.word name,.word (index+1),.word 0]⟩ := op.label | none
  return (name,index)

def program (a : IBF.Raw) (i : Nat) (kind : Nat) : Option _root_.Site.Body := do
  let body ← a.records[i]?
  guard (body.frame.metadata[0]? == some kind)
  _root_.Site.program (Array.range a.literals.size) body

-- A uniquely named class in this file and its ordinary instance methods.
-- The project adapter independently checks reopening and inheritance.
def locate (a : IBF.Raw) (index : Nat) (name : String) :
    Option (String × Nat × String × Nat) := do
  let top ← program a 0 0
  let mut found := none
  for (id,k) in top.code.toList.filterMap classRef do
    let klass ← program a k 3
    let methods := klass.code.toList.filterMap methodRef
    if !methods.any (·.2 == index) then continue
    let [(label,_)] := methods.filter (·.2 == index) | none
    let owner ← ReturnLaw.method a.literals id
    let caller ← ReturnLaw.method a.literals label
    let [(_,dest)] := methods.filter (fun r => ReturnLaw.method a.literals r.1 == some name) | none
    guard (found.isNone && dest != index)
    found := some (owner,k,caller,dest)
  found

-- In this IBF version the keyword metadata consists of four native
-- 32-bit words. For required keys the first two counts agree, the
-- hidden bits slot follows the parameters and no keyword rest exists.
-- Restrict to short argument lists on the supported little-endian ABI.
def keywordTable (count n : Nat) : Array UInt8 :=
  if count == 0 then #[]
  else #[count.toUInt8,0,0,0,count.toUInt8,0,0,0,n.toUInt8,0,0,0,0,0,0,0]

def formals (a : IBF.Raw) (body : IBF.Body) (label : String) (n : Nat)
    (literal : Bool) : Option (List String × List String × Option String) := do
  let f := body.frame
  guard (f.metadata[0]? == some 1 && f.optional.isEmpty && f.keywords.size ≤ n &&
    n < Contracts.limit && f.keywordFlags.data == keywordTable f.keywords.size n)
  let lead := n - f.keywords.size
  let size := if f.keywords.isEmpty then n else n+1
  let flags := (if lead == 0 then 0 else 1) + (if f.keywords.isEmpty then 0 else 16)
  -- MRI 4.1 compile.c records use_block at bit 12 and has_block at
  -- bit 6. Only the second adds a parameter slot at block_start.
  let bits ← f.metadata[1]?
  let explicit := literal && (bits == flags+64 || bits == flags+4096+64)
  guard (bits == flags || (literal && bits == flags+4096) || explicit)
  let width := if explicit then size+1 else size
  guard (f.metadata[2]? == some width && f.metadata[3]? == some lead &&
    f.metadata[6]? == some (if explicit then size else 0) && f.locals.size ≥ width)
  guard ((← ReturnLaw.method a.literals (← f.metadata[9]?)) == label)
  let values ← (f.locals.toList.take n).mapM (ReturnLaw.method a.literals)
  let keys ← f.keywords.toList.mapM (_root_.Site.sym a.literals)
  guard (values.eraseDups.length == n && values.drop lead == keys)
  let block ← if explicit then do
    let name ← ReturnLaw.method a.literals (← f.locals[size]?)
    guard (!values.contains name)
    pure (some name)
  else pure none
  return (values,keys,block)

def layout (a : IBF.Raw) (index : Nat) (c : Call) : Option Layout := do
  let (owner,k,caller,dest) ← locate a index c.method
  let body ← a.records[index]?
  let returned ← a.records[dest]?
  let (inputs,inputKeywords,arg) ← formals a body caller c.argc false
  guard (arg = none)
  let (parameters,keys,param) ← formals a returned c.method c.argc c.block?.isSome
  guard (keys == c.keys)
  let slots := (List.range c.argc).map fun i => body.frame.locals.size-1-i
  return ⟨owner,k,caller,inputs,inputKeywords,slots,dest,parameters,param⟩

def Valid (a b : IBF.Raw) (index pc : Nat) (c : Call) (info : Binding) :=
  0 < c.argc ∧ c.argc < Contracts.limit ∧
  layout a index c = some info.toLayout ∧ layout b index c = some info.toLayout ∧
  a.records[info.definition]? = b.records[info.definition]? ∧
  (a.nodes[info.definition]?).map (·.root) = some info.rootBefore ∧
  (b.nodes[info.definition]?).map (·.root) = some info.rootAfter ∧
  info.blockBefore? = blockRoot a c ∧ info.blockAfter? = blockRoot b c ∧
  ∃ g h, a.records[index]?.bind Linear.blockGraph = some g ∧
    b.records[index]?.bind Linear.blockGraph = some h ∧
    Pushes g pc info.slots.reverse ∧ Pushes h pc info.slots.reverse

def inspect (a b : IBF.Raw) (index pc : Nat) (c : Call) :
    Option {info // Valid a b index pc c info} := do
  if size : 0 < c.argc ∧ c.argc < Contracts.limit then
    match left : layout a index c with
    | some data =>
      if ok : layout b index c = some data ∧
          a.records[data.definition]? = b.records[data.definition]? then
        let some u := a.nodes[data.definition]? | none
        let some v := b.nodes[data.definition]? | none
        match hg : a.records[index]?.bind Linear.blockGraph, hh : b.records[index]?.bind Linear.blockGraph with
        | some g,some h =>
          let ⟨j,p⟩ ← push g data.slots.reverse
          let ⟨k,q⟩ ← push h data.slots.reverse
          if good : j = pc ∧ k = pc ∧
              (a.nodes[data.definition]?).map (·.root) = some u.root ∧
              (b.nodes[data.definition]?).map (·.root) = some v.root then
            return ⟨⟨data,u.root,v.root,blockRoot a c,blockRoot b c⟩,size.1,size.2,left,ok.1,ok.2,good.2.2.1,good.2.2.2,
              rfl,rfl,g,h,hg,hh,good.1 ▸ p,good.2.1 ▸ q⟩
          none
        | _,_ => none
      none
    | none => none
  none

def binding (a b : IBF.Raw) (index pc : Nat) (c : Call) : Option Binding :=
  (inspect a b index pc c).map Subtype.val

theorem bound {a b index pc c info}
    (ok : binding a b index pc c = some info) : Valid a b index pc c info := by
  obtain ⟨hit,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact hit.property

-- On every modeled path to this call, all argument operands still have
-- their values at method entry, including on the post-correction side.
def Delivered (a : IBF.Raw) (index pc : Nat) (c : Call) (info : Layout) : Prop :=
  ∃ body target g, a.records[index]? = some body ∧ a.records[info.definition]? = some target ∧
    locate a index c.method = some (info.owner,info.klass,info.caller,info.definition) ∧
    formals a body info.caller c.argc false = some (info.inputs,info.inputKeywords,none) ∧
    formals a target c.method c.argc c.block?.isSome = some (info.parameters,c.keys,info.blockParameter?) ∧
    info.slots = (List.range c.argc).map (fun i => body.frame.locals.size-1-i) ∧
    Linear.blockGraph body = some g ∧
    ∀ {H : Type} {p : Pool} {rt : Runtime H} {start s : State H}, Reached p g rt start pc s →
      ∃ vs, info.slots.reverse.mapM (fun i => start.locals[i]?) = some vs ∧
        s = {start with stack := vs ++ start.self :: start.stack}

theorem delivered {a index c info pc g}
    (built : layout a index c = some info)
    (decoded : a.records[index]?.bind Linear.blockGraph = some g)
    (reads : Pushes g pc info.slots.reverse) :
    Delivered a index pc c info := by
  simp [layout,guard,Option.bind_eq_some_iff] at built
  obtain ⟨owner,k,caller,dest,binding,body,hb,target,ht,inputs,keys,_,hc,rfl,params,_,_,hd,rfl,rfl⟩ := built
  rw [hb] at decoded
  exact ⟨body,target,g,hb,ht,binding,hc,hd,rfl,decoded,fun path => actual reads path⟩

theorem Valid.delivered {a b index pc c info}
    (ok : Valid a b index pc c info) :
    Delivered a index pc c info.toLayout ∧ Delivered b index pc c info.toLayout := by
  obtain ⟨_,_,left,right,_,_,_,_,_,g,h,x,y,u,v⟩ := ok
  exact ⟨Forward.delivered left x u,Forward.delivered right y v⟩

end Flow.Scoped.Forward
