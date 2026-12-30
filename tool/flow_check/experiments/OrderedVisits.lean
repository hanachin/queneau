import Collected
import BodyProtocols
import BodyRequirements

/-! An independent consumer of the accepted stack plan. Ask for an
    integer in the slot only upon reaching the actual comparison. The
    predicate may be skipped even by a normal invocation. No condition
    is imposed on the type of the argument at method entry. -/
namespace OrderedVisits
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

structure Read where
  body : Nat
  pc : Nat
  target : Nat
  slot : Nat
  event : Nat
  test : Test
  deriving DecidableEq

def Read.load (r : Read) := word "getlocal_WC_0" (r.slot+3)
def Read.rule (r : Read) := Rule.reversed r.load r.event r.test

def Read.permits (r : Read) (allow : Label → Bool) :=
  r.rule.old.toList.all allow && r.rule.new.toList.all allow

-- The report cannot be supplied by a caller. There is one record
-- per obligation in the production plan, including nested handlers.
def inspect (args : List String) (a : Image) (i : Nat) (t : Point) : Option (List Read) :=
  match t.part with
  | .law _ (.reversed ⟨"getlocal_WC_0",0,[.word (n+3)]⟩ event test) _ _ =>
    let r : Read := ⟨i,t.x,t.y,n,event,test⟩
    if authorized args a.pool (atIndex a i) r.rule && !Site.numeric args a.pool (atIndex a i) r.load
    then some [r] else none
  | _ => none

def collect (args : List String) (a b : Image) :=
  let required := obligations (plans 128 args a b)
  Context.collect (fun i => Context.collect (inspect args a i) (required i)) (List.range a.bodies.size)

def audit (args : List String) (left right : IBF.Input) : Except String (Option (List Read)) := do
  let some (a,b) ← Site.readPair args left right | return none
  if Exec.check 128 args a b then return collect args a b
  return none

variable {args : List String} {a b : Image} {rs : List Read}
  {H : Type} {host : Host H} {initial : Process H}

-- Check the other direction as well. An item in the report is
-- evidence for this particular source slot and pair of PCs only.
structure Read.Checked (args : List String) (a b : Image) (r : Read) : Prop where
  bound : r.body < a.bodies.size
  point : ∃ t ∈ obligations (plans 128 args a b) r.body, t.x = r.pc ∧ t.y = r.target ∧
    ∃ start u v, t.part = .law start r.rule u v
  order : OrderedRead.valid args a.pool (atIndex a r.body) r.load r.event r.test
  original : Site.numeric args a.pool (atIndex a r.body) r.load = false
  predicate : "numeric-predicates" ∈ args
  named : ∃ name, producer a.pool (atIndex a r.body) r.load = some name ∧
    ("integer-order:" ++ name) ∈ args

theorem reported (ok : collect args a b = some rs) {r : Read} (mem : r ∈ rs) :
    r.Checked args a b := by
  obtain ⟨i,inside,_,row,found⟩ := Context.sourceOfMember ok mem
  obtain ⟨t,belongs,_,chosen,member⟩ := Context.sourceOfMember row found
  unfold inspect at chosen
  split at chosen <;> try contradiction
  rename_i first n e test u v part
  simp [Option.ite_none_right_eq_some, Read.rule] at chosen
  obtain ⟨⟨permission,notNumeric⟩,rfl⟩ := chosen
  obtain rfl := List.mem_singleton.mp member
  have valid := OrderedRead.needed permission notNumeric
  obtain ⟨pred,⟨_,name,_,got,allow,_⟩,_⟩ := OrderedRead.components valid
  exact ⟨List.mem_range.mp inside,⟨t,belongs,rfl,rfl,first,u,v,part⟩,
         valid,notNumeric,pred,name,got,allow⟩

-- The two operations below are evaluated only on the integer in the
-- slot at this visit, with this stack, aliases, heap and exception state.
-- There is no assumption about another value or the opposite comparison.
def Read.AtOperands (r : Read) (p : Machine.Pool) (vm : Runtime H) (s : State H) :=
  ∃ n, s.locals[r.slot]? = some (.integer n) ∧ ∀ log,
    scalar p vm (send r.test.op 1) (.live (put (put s (.integer 0)) (.integer n)) log) =
      boolean s log (Arithmetic.op 0 n r.test) ∧
    scalar p vm (send r.test.reverse.pred 0) (.live (put s (.integer n)) log) =
      boolean s log (Arithmetic.pred n r.test.reverse)

def Read.Holds (a : Image) (host : Host H) (initial : Process H) (r : Read) :=
  ∀ s, Origin.At a host initial r.body r.pc s →
    r.AtOperands a.pool (host.vm r.body) s ∧ r.permits (host.router.allow a.pool r.body)

variable {r : Read} {p : Machine.Pool} {vm : Runtime H} {s : State H}

theorem Read.local (here : r.AtOperands p vm s) (log : History) :
    Exec.Local p vm s log r.rule := by
  obtain ⟨n,read,calls⟩ := here
  obtain ⟨left,right⟩ := calls log
  refine ⟨r.slot,.integer n,rfl,read,⟨⟨some (compare n 0),rfl,?_,?_⟩⟩⟩
  · rw [(Arithmetic.sign n r.test).2.1] at left
    exact left
  · rw [(Arithmetic.sign n r.test.reverse).2.2] at right
    exact right

-- The normal declarations imply this smaller condition. This lemma
-- keeps the stronger quantifiers out of the file theorem.
theorem Read.declared {b : Body}
    (valid : OrderedRead.valid args p b r.load r.event r.test)
    (value : Integers.supplied p vm s (.slot r.slot))
    (order : Integers.comparisons p vm)
    (ordinary : Source.Standard p vm Arithmetic.integers false r.test.reverse) :
    r.AtOperands p vm s := by
  obtain ⟨v,read,typed⟩ := value
  cases v <;> try contradiction
  rename_i n
  refine ⟨n,read,?_⟩
  intro log
  obtain ⟨done⟩ := Context.orderedRead_standard valid order ordinary (.integer n) trivial s log
  have sign : done.order = some (compare n 0) := done.typed
  rw [(Arithmetic.sign n r.test).2.1,(Arithmetic.sign n r.test.reverse).2.2,← sign]
  exact ⟨done.op,done.pred⟩

-- It suffices to resolve the two sends for the current operands.
theorem Read.selected {n : Int} (read : s.locals[r.slot]? = some (.integer n))
    (op : vm.primitive p (send r.test.op 1) (put (put s (.integer 0)) (.integer n)) =
      .ok (put s (.bool (Arithmetic.op 0 n r.test))))
    (pred : vm.primitive p (send r.test.reverse.pred 0) (put s (.integer n)) =
      .ok (put s (.bool (Arithmetic.pred n r.test.reverse)))) :
    r.AtOperands p vm s := by
  refine ⟨n,read,?_⟩
  intro log
  simp only [send] at op pred
  simp [scalar,step,Flow.Machine.advance,send,applyEffect,op,pred,record,boolean]

theorem Read.builtins {n : Int} (read : s.locals[r.slot]? = some (.integer n))
    (ops : Arithmetic.Builtins p vm) : r.AtOperands p vm s :=
  selected read (ops.binary r.test 0 n s) (ops.unary r.test.reverse n s)

theorem visit {i : Nat} {t : Point} {s : State H}
    (ok : inspect args a i t = some rs) (seen : Origin.At a host initial i t.x s)
    (inputs : ∀ r ∈ rs, r.Holds a host initial) (log : History) :
    Need args a.pool (host.vm i) s log t.part ∧ localOnly (host.router.allow a.pool i) t.part := by
  unfold inspect at ok
  split at ok <;> try contradiction
  rename_i _ n e test _ _ part
  simp [Option.ite_none_right_eq_some, Read.rule] at ok
  obtain ⟨_,rfl⟩ := ok
  obtain ⟨current,localOps⟩ := inputs _ List.mem_cons_self s seen
  rw [part]
  exact ⟨Read.local current log,localOps⟩

theorem conditions (link : LinkedImage 128 args a b (plans 128 args a b))
    (report : collect args a b = some rs) (inputs : ∀ r ∈ rs, r.Holds a host initial) :
    Stack.Conditions args a (obligations (plans 128 args a b)) host initial := by
  intro n i stack pc s log reached t mem atPC
  subst pc
  have bound := Uniform.bound link (List.mem_filter.mp mem).1
  obtain ⟨_,body,each⟩ := Context.contained report (List.mem_range.mpr bound)
  obtain ⟨_,found,subset⟩ := Context.contained body mem
  exact visit found ⟨n,stack,log,reached⟩ (fun r hit => inputs r (each r (subset r hit))) log

theorem binary {left right : IBF.Input} (ok : audit args left right = .ok (some rs)) :
    ∃ a b count, Site.readPair args left right = .ok (some (a,b)) ∧
      Exec.verify 128 args left right = .ok (some count) ∧
      (∀ r ∈ rs, r.Checked args a b) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        (∀ r ∈ rs, r.Holds a host (start i x s)) →
        Agreement a b host (start i x s) (start i y s) := by
  cases read : Site.readPair args left right <;> simp [audit,read,bind,Except.bind,pure,Except.pure] at ok
  rename_i v
  cases v <;> simp at ok
  rename_i pair
  obtain ⟨a,b⟩ := pair
  split at ok <;> simp at ok
  rename_i checked
  let total := ((a.bodies.zip b.bodies).filter (fun (l,r) => decide (l ≠ r))).size
  have done : Exec.verify 128 args left right = .ok (some total) := by
    simp [Exec.verify,read,bind,Except.bind,pure,Except.pure,checked,total]
  obtain ⟨_,_,same,link⟩ := linked_image done
  rw [read] at same
  cases same
  refine ⟨a,b,total,rfl,done,fun _ mem => reported ok mem,?_⟩
  intro H vm i x y s entry inputs
  apply agreement_of_obligations link _ (conditions link ok inputs)
  refine ⟨.nil,.pc ?_⟩
  rcases entry with ⟨rfl,rfl⟩ | option
  · exact (link.bodies i).entry
  · exact (link.bodies i).optional.2 _ option

end OrderedVisits

#print axioms OrderedVisits.reported
#print axioms OrderedVisits.Read.local
#print axioms OrderedVisits.Read.declared
#print axioms OrderedVisits.Read.selected
#print axioms OrderedVisits.Read.builtins
#print axioms OrderedVisits.visit
#print axioms OrderedVisits.conditions
#print axioms OrderedVisits.binary
