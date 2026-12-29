import BodyPlan

/-! Pointwise obligations at actual call sites. The common prefix is
    already executed by tick. In particular an error when loading a
    receiver or evaluating a message needs no law about the next call. -/
namespace Site.Exec
open Flow Flow.Machine
variable {H : Type} {p : Pool} {vm : Runtime H} {s : State H} {log : History}

-- Small integers have a fixed order. The numeric contract supplies
-- the order of an opaque number, including unordered comparison (NaN).
def ordered (v : Value) (ord : Option Ordering) : Prop :=
  match v with
  | .integer i => ord = some (compare i 0)
  | .ref _ => True
  | _ => False

def put (s : State H) (v : Value) := {s with stack := v :: s.stack}

def boolean (base : State H) (log : History) (b : Bool) : Batch H :=
  .live (put base (.bool b)) log

-- Comparisons and predicates use ordinary pure numeric dispatch. Model
-- the receiver and argument explicitly. An operator call with a saved
-- zero below the loaded value goes through the reversed protocol.
structure Number (p : Pool) (vm : Runtime H) (t : Test) (rev : Bool)
    (v : Value) (base : State H) (log : History) where
  order : Option Ordering
  typed : ordered v order
  op : scalar p vm (send t.op 1) (.live
    (if rev then put (put base (.integer 0)) v else put (put base v) (.integer 0)) log) =
    boolean base log (compareZero (if rev then order.map Ordering.swap else order) t)
  pred : scalar p vm (send (if rev then t.reverse else t).pred 0) (.live (put base v) log) =
    boolean base log (predicate order (if rev then t.reverse else t))

def Numeric (p : Pool) (vm : Runtime H) (t : Test) (s : State H) (log : History) :=
  ∃ v base, s = put base v ∧ Nonempty (Number p vm t false v base log)

def Reversed (p : Pool) (vm : Runtime H) (l : Label) (t : Test) (s : State H) (log : History) :=
  ∃ i v, l = word "getlocal_WC_0" (i+3) ∧ s.locals[i]? = some v ∧
    Nonempty (Number p vm t true v s log)

theorem numeric {t : Test} (h : Numeric p vm t s log) :
    Ready (scalar p vm) (.live s log) (.number #[] t) := by
  obtain ⟨v,base,rfl,⟨d⟩⟩ := h
  exact ⟨⟨d.order,boolean base log,.live (put (put base v) (.integer 0)) log,
    rfl,d.op,d.pred⟩⟩

-- The predicate obligation is at the normal exit of the common
-- operand. An exception or an interrupt bypasses both final sends.
def OrderedTest (p : Pool) (vm : Runtime H) (q : OrderTest) (s : State H) (log : History) :=
  ExchangeReady (scalar p vm) q.exchange (.live s log) ∧
    ∀ u h, run (scalar p vm) q.expression (.live s log) = .live u h → Numeric p vm q.test u h

theorem orderTest {q : OrderTest} (ok : OrderedTest p vm q s log) :
    Ready (scalar p vm) (.live s log) (.orderTest q) := by
  refine ⟨ok.1,?_⟩
  cases out : run (scalar p vm) q.expression (.live s log) with
  | live u h => exact numeric (ok.2 u h out)
  | stop e h => exact ⟨⟨none,fun _ => .stop e h,.stop e h,rfl,rfl,rfl⟩⟩

private theorem read_local (p : Pool) (vm : Runtime H) {v : Value} {i : Nat} (event : Nat)
    (log : History) (h : s.locals[i]? = some v) :
    scalar p vm (word "getlocal_WC_0" (i+3) event) (.live s log) = .live (put s v) log := by
  have read : advance p vm (word "getlocal_WC_0" (i+3) event) s = (false,.take 0 (put s v)) := by
    change (false,localSlot true (i+3) s) = _
    simp [localSlot,h,put]
  simp [scalar,step,read,record]

theorem reversed {l : Label} {e : Nat} {t : Test} (h : Reversed p vm l t s log) :
    Ready (scalar p vm) (.live s log) (.reversed l e t) := by
  obtain ⟨i,v,rfl,look,⟨d⟩⟩ := h
  exact ⟨⟨d.order,boolean s log,.live (put s v) log,.live (put (put s (.integer 0)) v) log,
    read_local p vm e log look,read_local p vm (s := put s (.integer 0)) 0 log look,d.op,d.pred⟩⟩

-- Preparing an exception may itself fail. The state on success has the
-- receiver of raise at the top. This includes the world after .new.
inductive Prepared (H : Type) where
  | object (v : Value) (s : State H)
  | failed (e : Value) (s : State H)

def materialize (log : History) : Prepared H → Batch H
  | .object v t => .live (put t v) log
  | .failed e t => .stop (.raised e t) log

def deliver (log : History) (raise : Value → State H → Value × State H) : Prepared H → Batch H
  | .object v t =>
    let out := raise v t
    .stop (.raised out.1 out.2) log
  | .failed e t => .stop (.raised e t) log

structure Factory (p : Pool) (vm : Runtime H) (n : Nat) (s : State H) (log : History) where
  constructor : Prepared H
  fromClass : Prepared H
  fromInstance : Value → State H → Prepared H
  raise : Value → State H → Value × State H
  operands : n+2 ≤ s.stack.length
  newCall : scalar p vm (send "new" n) (.live s log) = materialize log constructor
  direct : scalar p vm (send "raise" (n+1) 20) (.live s log) = deliver log raise fromClass
  byClass : fromClass = constructor
  byInstance : ∀ v t, constructor = .object v t → fromInstance v t = .object v t
  indirect : ∀ v t, constructor = .object v t →
    scalar p vm (send "raise" 1 20) (.live (put t v) log) =
      deliver log raise (fromInstance v t)

theorem factory {n : Nat} (d : Factory p vm n s log) :
    ∃ e u, run (scalar p vm) (Rule.exception #[] n).old (.live s log) = .stop (.raised e u) log ∧
      run (scalar p vm) (Rule.exception #[] n).new (.live s log) = .stop (.raised e u) log := by
  change ∃ e u, scalar p vm (send "raise" 1 20) (scalar p vm (send "new" n) (.live s log)) =
    .stop (.raised e u) log ∧ scalar p vm (send "raise" (n+1) 20) (.live s log) = .stop (.raised e u) log
  rw [d.newCall,d.direct,d.byClass]
  cases h : d.constructor with
  | failed e t => exact ⟨e,t,rfl,rfl⟩
  | object v t =>
    rw [materialize,d.indirect v t h,d.byInstance v t h]
    exact ⟨_,_,rfl,rfl⟩

end Site.Exec
