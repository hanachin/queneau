import GuardedNumbers

/-! A global receiver, a constant integer argument, then a send.
    Extract evidence on both images. The name is a search key only,
    and makes no promise about the actual dispatch. -/
namespace GuardedNumbers.Indexed
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Site.Exec.Stack.Origin

structure Query where
  number : Demand
  global : Nat
  event : Nat
  literal : Label
  method : Nat
  argument : Int
  deriving DecidableEq

def Query.get (p : Query) := word "getglobal" p.global p.event
def Query.call (p : Query) : Label := ⟨"send",0,[.call (p.method+1) 16 1 [],.word 0]⟩
def Query.base (p : Query) := previous (previous p.number.store.fromPC p.literal) p.get

-- Require the same source, store, read and lookup on both sides. The
-- two symbols and literal are checked in each image's own literal pool.
def Query.Valid (p : Query) (a : Image) (i : Nat) (globalName methodName : String) : Prop :=
  let b := atIndex a i
  let q := p.number
  Local.assigned a i q.slot q.read (fun _ => true) ∧
    NumberStores.rowsFor a i q.slot q.read = some [q.store] ∧
    (fetch b q.read).map Op.label = some q.load ∧
    (fetch b q.store.fromPC).map Op.label = some q.store.source ∧
    q.store.source = p.call ∧ a.pool[p.method]? = some (symbol methodName) ∧
    (fetch b p.base).map Op.label = some p.get ∧ a.pool[p.global]? = some (symbol globalName) ∧
    (fetch b (previous q.store.fromPC p.literal)).map Op.label = some p.literal ∧
    Binding.constant a.pool p.literal = some (.integer p.argument) ∧
    preceding b (fun _ => true) [p.literal,p.get] q.store.fromPC

instance (p : Query) (a : Image) (i : Nat) (g m : String) : Decidable (p.Valid a i g m) := by
  unfold Query.Valid
  dsimp only
  infer_instance

def inspect (b : Image) (g m : String) (arg : Int) (a : Image)
    (root i pc : Nat) (part : Part) : Option Query := do
  let body := atIndex a i
  let .number r ⟨"getlocal_WC_0",e,[.word (n+3)]⟩ test :=
    Source.infer body (fun _ => true) pc part | none
  let some [w] := NumberStores.rowsFor a i n r | none
  let .call (method+1) .. :: _ := w.source.operands | none
  let argOp ← Local.before body w.fromPC
  let ⟨"getglobal",event,[.word id]⟩ := (← Local.before body argOp.pc).label | none
  let p : Query := ⟨⟨root,n,r,e,w,test⟩,id,event,argOp.label,method,arg⟩
  guard (p.Valid a i g m ∧ p.Valid b i g m)
  return p

variable {a b : Image} {g m : String} {arg : Int} {root i pc x : Nat} {part : Part}
  {p : Query} {H : Type} {host : Host H} {initial : Process H} {s t : State H}
  {eligible : H → Value → Prop} {args : List String}

theorem checked (ok : inspect b g m arg a root i pc part = some p) :
    p.number.root = root ∧ p.argument = arg ∧ p.Valid a i g m ∧ p.Valid b i g m ∧
    Source.infer (atIndex a i) (fun _ => true) pc part =
      .number p.number.read p.number.load p.number.test := by
  unfold inspect at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨valid,rfl⟩ := ok
  exact ⟨rfl,rfl,valid.1,valid.2,by assumption⟩

-- This property is observed when the global read succeeds, so that
-- later changes to the backreference cannot alter the argument proof.
def Read (a : Image) (host : Host H) (initial : Process H) (i : Nat)
    (p : Query) (eligible : H → Value → Prop) :=
  ∀ u, At a host initial i p.base u → ∀ k v,
    (step a.pool (host.vm i) p.get u).2 = .take k v →
      ∃ z tail, v.stack = z :: tail ∧ eligible v.world z

theorem receiver (cert : p.Valid a i g m)
    (init : Started a initial) (seen : At a host initial i p.number.store.fromPC t)
    (calls : Scope.Opaque a host) (out : Read a host initial i p eligible) :
    ∃ z tail, t.stack = .integer p.argument :: z :: tail ∧ eligible t.world z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,lit,path⟩ := cert
  rw [← calls i] at path
  cases past init seen path with
  | step _ _ push prev =>
    rw [Binding.constant_step lit] at push
    cases push
    cases prev with
    | step _ used read _ =>
      obtain ⟨z,tail,stack,prop⟩ := out _ used _ _ read
      exact ⟨z,tail,congrArg _ stack,prop⟩

def integer : Value → Prop := Source.IsNumber (fun _ => False)

def Answer (a : Image) (host : Host H) (initial : Process H)
    (i : Nat) (p : Query) (eligible : H → Value → Prop) :=
  ∀ u, At a host initial i p.number.store.fromPC u → ∀ z tail,
    u.stack = .integer p.argument :: z :: tail → eligible u.world z → ∀ k v,
    (step a.pool (host.vm i) p.call u).2 = .take k v → p.number.feeds a host i v →
    ∃ w rest, v.stack = w :: rest ∧ integer w

def requires (a : Image) (host : Host H) (s : State H) (x i : Nat) (p : Query) :=
  let q := p.number
  let startAt := start q.root x s
  Slots.Preserve a host startAt i q.slot q.read integer (Slots.data (atIndex a i) q.slot q.read) ∧
    Source.Standard a.pool (host.vm i) (fun _ => False) false q.test ∧
    ∃ eligible, Read a host startAt i p eligible ∧ Answer a host startAt i p eligible

theorem sound (ok : inspect b g m arg a root i pc part = some p)
    (init : Started a (start root x s)) (seen : At a host (start root x s) i pc t)
    (calls : Scope.Opaque a host) (given : requires a host s x i p) (log : History) :
    Need args a.pool (host.vm i) t log part := by
  obtain ⟨rfl,_,cert,_,inferred⟩ := checked ok
  obtain ⟨keep,ops,_,out,typed⟩ := given
  have ⟨assigned,rows,_,_,sendEq,_⟩ := cert
  apply Source.infer_sound (domain := fun _ => False) init seen _ log
  rw [calls i,inferred]
  refine ⟨fun _ visit => ?_,ops⟩
  rw [← calls i] at assigned
  apply Slots.assigned_value init visit assigned keep
  apply Demand.contributing rows (calls i)
  intro u atCall k v go used
  obtain ⟨z,rest,top,prop⟩ := receiver cert init atCall calls out
  rw [sendEq] at go
  exact typed u atCall z rest top prop k v go used

def scheme (b : Image) (g m : String) (arg : Int) : Context.Scheme Query where
  inspect _ := inspect b g m arg
  requires _ := requires
  sound := sound

-- Invert the two collects in a row. This also checks that an output
-- claim names the point where it was produced, including handler rows.
private theorem member {α β : Type} {f : α → Option (List β)} {xs : List α} {ys : List β} {y : β}
    (ok : Context.collect f xs = some ys) (mem : y ∈ ys) :
    ∃ x ∈ xs, ∃ zs, f x = some zs ∧ y ∈ zs := by
  induction xs generalizing ys with
  | nil => simp [Context.collect] at ok; subst ys; contradiction
  | cons x xs ih =>
    simp [Context.collect,Option.bind_eq_some_iff] at ok
    obtain ⟨first,found,last,more,rfl⟩ := ok
    rcases List.mem_append.mp mem with here | later
    · exact ⟨x,by simp,first,found,here⟩
    · obtain ⟨z,h,rest⟩ := ih more later
      exact ⟨z,by simp [h],rest⟩

theorem emitted {α : Type} {f : Context.Scheme α} {cs : List (Context.Claim α)}
    {c : Context.Claim α} {maps : Maps}
    (ok : f.gather args a maps root = some cs) (mem : c ∈ cs) :
    ∃ point ∈ maps c.index, point.x = c.pc ∧
      f.inspect args a root c.index c.pc point.part = some c.demand := by
  simp [Context.Scheme.gather,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨j,_,_,row,inside⟩ := member ok.2 mem
  obtain ⟨site,location,_,result,inList⟩ := member row inside
  unfold Context.Scheme.point at result
  split at result <;> try (cases result; contradiction)
  obtain ⟨d,there,rfl⟩ := Option.map_eq_some_iff.mp result
  obtain rfl := List.mem_singleton.mp inList
  exact ⟨site,location,rfl,there⟩

#print axioms emitted

theorem file {left right : IBF.Input} {rows : Context.Rows Query}
    (pair : Site.readPair args left right = .ok (some (a,b)))
    (ok : (scheme b g m arg).audit 128 args left right = .ok (some rows)) :
    (∃ count, Site.Exec.verify 128 args left right = .ok (some count)) ∧
    rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
    ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
      (∀ c ∈ cs, c.demand.number.root = i ∧ c.demand.argument = arg ∧
        c.demand.Valid a c.index g m ∧ c.demand.Valid b c.index g m) ∧
      ∀ {W : Type} (host : Host W) (x y : Nat) (s : State W),
      ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
      Scope.Opaque a host → (∀ c ∈ cs, requires a host s x c.index c.demand) →
      Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨_,_,n,eq,cert,ls,rs,all⟩ := (scheme b g m arg).file ok
  rw [pair] at eq
  cases eq
  have valid : (scheme b g m arg).inventory args a (plans 128 args a b) = some rows := by
    simp [Context.Scheme.audit,pair,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · simpa using ok
    · cases ok
  refine ⟨⟨n,cert⟩,ls,rs,?_⟩
  intro i bound
  obtain ⟨cs,here,agreement⟩ := all i bound
  refine ⟨cs,here,?_,agreement⟩
  intro c mem
  obtain ⟨_,_,_,found⟩ := emitted (((scheme b g m arg).indexed valid).2 i bound |>.trans here) mem
  obtain ⟨atRoot,pos,old,new,_⟩ := checked (show inspect b g m arg a i c.index c.pc _ = some c.demand from found)
  exact ⟨atRoot,pos,old,new⟩

#print axioms checked
#print axioms receiver
#print axioms sound
#print axioms file
end GuardedNumbers.Indexed
