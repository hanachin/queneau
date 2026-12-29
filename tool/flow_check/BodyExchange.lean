import BodyMoved
import BodyParameters

/-! Integer comparison with a moved literal. The only arithmetic
    hypotheses are the individual operations on integer operands. The
    type of an effectful expression is needed solely on normal return. -/
namespace Site.Exec.Stack.Integers
open Flow Flow.Machine Operands Exchange

variable {H : Type} {p : Pool} {vm : Runtime H} {s : State H} {c : Change}

def integer : Value → Prop
  | .integer _ => True
  | _ => False

def comparisons (p : Pool) (vm : Runtime H) : Prop :=
  ∀ (r : Exchange.Relation) (x y : Int) (s : State H), p[r.index]? = some (symbol r.name) →
    vm.primitive p r.call (put (put s (.integer x)) (.integer y)) =
      .ok (put s (.bool (r.eval x y)))

def supplied (p : Pool) (vm : Runtime H) (s : State H) : Producer → Prop
  | .slot n => Local.Has integer s n
  | .operation op => Produces p vm op (fun _ => integer)

private theorem result {src : Producer} {code : List Label} {t : State H} {v : Value} {rest : List Value}
    (found : identify code = some src) (given : supplied p vm s src)
    (done : Evaluation p vm s code t) (stack : t.stack = v :: rest) : integer v := by
  unfold identify at found
  split at found
  · cases found
    exact localValue (property := integer) done stack given
  · split at found
    · cases found
      exact operation (property := fun _ => integer) done stack given
    · contradiction
  · contradiction

theorem push {l : Label} {x : Int} (found : immediate p l = some x) (e : Nat)
    (s : State H) (log : History) :
    scalar p vm {l with event := e} (.live s log) = .live (put s (.integer x)) log := by
  unfold immediate at found
  split at found
  · cases found; rfl
  · cases found; rfl
  · rename_i event i
    cases h : Flow.Machine.literal p i with
    | none => rw [h] at found; contradiction
    | some v =>
      rw [h] at found
      cases v <;> try contradiction
      rename_i z
      change some z = some x at found
      cases found
      simp [scalar,step,Flow.Machine.advance,h,record,put]
  · contradiction

private theorem comparison (ops : comparisons p vm) {r : Exchange.Relation}
    (op : p[r.index]? = some (symbol r.name)) (x y : Int) (s : State H) (log : History) :
    scalar p vm r.call (.live (put (put s (.integer x)) (.integer y)) log) =
      .live (put s (.bool (r.eval x y))) log := by
  have h : step p vm r.call (put (put s (.integer x)) (.integer y)) =
      (⟨r.call,(put (put s (.integer x)) (.integer y)).stack,false⟩,
        Action.take 0 (put s (.bool (r.eval x y)))) := by
    change ((⟨r.call,_,false⟩ : Event),
      applyEffect (vm.primitive p r.call (put (put s (.integer x)) (.integer y)))) = _
    rw [ops r x y s op]
    rfl
  simp [scalar,h,record]

def inspect (p : Pool) (c : Change) : Option Producer := do
  guard (immediate p c.literal).isSome
  guard (p[c.test.index]? = some (symbol c.test.name))
  guard (p[c.test.flip.index]? = some (symbol c.test.flip.name))
  guard (height c.expression.toList.reverse == some 1)
  identify c.expression.toList.reverse

theorem established {src : Producer} (size : Primitives p vm) (ops : comparisons p vm)
    (ok : Moved.Allowed p vm c.expression) (cert : inspect p c = some src)
    (given : supplied p vm s src) (log : History) :
    ExchangeReady (scalar p vm) c (.live s log) := by
  simp [inspect,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨lit,go,back,heightOk,producer⟩ := cert
  obtain ⟨x,found⟩ := Option.ne_none_iff_exists.mp lit
  have found := found.symm
  have putFirst : Site.run (scalar p vm) #[c.pivot] (.live s log) =
      .live (put s (.integer x)) log := push found _ s log
  have putLast (t : State H) (h : History) :
      scalar p vm c.literal (.live t h) = .live (put t (.integer x)) h :=
    push found c.literal.event t h
  have shape : c.saved = #[c.pivot] ++ Moved.clear c.expression := rfl
  rcases Moved.operand size ok heightOk s log (.integer x) with
    ⟨e,h,lhs,rhs⟩ | ⟨t,v,h,done,stack,lhs,rhs⟩
  · exact .stop (.stop e h) (by rw [shape,Site.append,putFirst,rhs]) lhs (fun _ => rfl)
  have typed : supplied p vm (Moved.empty s) src := by cases src <;> exact given
  have value := result producer typed done stack
  cases v <;> try contradiction
  rename_i y
  let base := {t with stack := s.stack}
  refine .done x y (fun b => .live (put base (.bool b)) h) ?_ ?_
  · rw [shape,Site.append,putFirst,rhs]
    exact comparison ops go x y base h
  · rw [lhs,putLast]
    exact comparison ops back y x base h

-- The last operation in the exchanged operand is precisely the
-- producer named by the predicate. A second return fact cannot be
-- borrowed from another send with the same name.
theorem producer_checked {args : List String} {b : Body} {q : OrderTest}
    (ok : authorized args p b (.orderTest q)) :
    inspect p q.exchange = some (.operation q.call) := by
  obtain ⟨_,call,checked,_⟩ := q.permissions ok
  simp only [Change.valid,Bool.and_eq_true,decide_eq_true_eq] at checked
  have found : identify q.exchange.expression.toList.reverse = some (.operation q.call) := by
    obtain ⟨xs,⟨name,event,ops⟩,test⟩ := q
    change name = "send" at call
    subst name
    simp [OrderTest.exchange,OrderTest.expression,identify]
  obtain ⟨⟨⟨⟨⟨⟨_,lit⟩,left⟩,right⟩,_⟩,size⟩,_⟩ := checked
  simp [inspect,lit,left,right,size,found,guard]

-- Instantiate both laws from the single successful result. In the
-- failure case the second continuation is never required. Nothing
-- assumes a stable result or a second evaluation of the expression.
theorem orderTest {q : OrderTest} (size : Primitives p vm) (ops : comparisons p vm)
    (ok : Moved.Allowed p vm q.expression)
    (cert : inspect p q.exchange = some (.operation q.call))
    (given : Produces p vm q.call (fun _ => integer))
    (ordinary : ∀ x base h, Nonempty (Number p vm q.test false (.integer x) base h))
    (s : State H) (log : History) : OrderedTest p vm q s log := by
  refine ⟨established size ops ok cert given log,?_⟩
  intro u h normal
  simp [inspect,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨_,_,_,heightOk,found⟩ := cert
  obtain ⟨done,v,stack⟩ := Operands.result normal size heightOk
  have typed := result found given done stack
  cases v <;> try contradiction
  rename_i x
  exact ⟨.integer x,{u with stack := s.stack},by cases u; simp_all only [put],ordinary _ _ _⟩

end Site.Exec.Stack.Integers
