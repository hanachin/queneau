import SitePieceMeaning

/-! Local semantics of the templates. S includes the value stack, external
    state and exceptional exits (absorbing). No axiom about the whole
    replacement is used. The assumptions below concern dispatch, typed
    operands, and evaluation in the presence of saved temporaries. -/
namespace Site
open Flow

variable {S : Type} (step : Step S)

-- Congruence for a sequence of local replacements. Each premise sees
-- its actual intermediate prefix, not the state at the interval entry.
theorem Series.compose {α : Type} {emit : α → Bool → Array Label}
    {start goal : Array Label} {ws : List (Substitution α)} {s : S}
    (connected : Series.links emit start goal ws)
    (same : ∀ w ∈ ws, run step (emit w.change false) (run step w.front s) =
      run step (emit w.change true) (run step w.front s)) :
    run step start s = run step goal s := by
  induction ws generalizing start with
  | nil => simp [Series.links] at connected; rw [connected]
  | cons w ws ih =>
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp connected
    rw [of_decide_eq_true first]
    refine Eq.trans ?_ (ih later (fun x h => same x (List.mem_cons_of_mem _ h)))
    simp only [Substitution.code,append,same w List.mem_cons_self]

-- A normal, effect-free instance exception() returns its receiver.
-- Both constructor entry points must also agree on exceptional exits.
structure ExceptionProtocol (n : Nat) (s : S) where
  create : S
  fromClass : S
  asException : S → S
  deliver : S → S
  constructor : step (send "new" n) s = create
  factory : fromClass = create
  identity : asException create = create
  direct : step (send "raise" (n+1) 20) s = deliver fromClass
  indirect : step (send "raise" 1 20) create = deliver (asException create)

-- none covers unordered comparisons including Float::NAN.
def compareZero (ord : Option Ordering) : Test → Bool
  | .zero => ord == some .eq
  | .positive => ord == some .gt
  | .negative => ord == some .lt

def predicate : Option Ordering → Test → Bool
  | some .eq,.zero | some .gt,.positive | some .lt,.negative => true
  | _,_ => false

structure NumericProtocol (t : Test) (s : S) where
  ord : Option Ordering
  result : Bool → S
  zero : S
  push : step (plain "putobject_INT2FIX_0_") s = zero
  op : step (send t.op 1) zero = result (compareZero ord t)
  pred : step (send t.pred 0) s = result (predicate ord t)

structure ReverseProtocol (l : Label) (e : Nat) (t : Test) (s : S) where
  ord : Option Ordering
  result : Bool → S
  loaded : S
  withZero : S
  read : step {l with event := e} s = loaded
  readAfterZero : step l (step (plain "putobject_INT2FIX_0_" e) s) = withZero
  op : step (send t.op 1) withZero = result (compareZero (ord.map Ordering.swap) t)
  pred : step (send t.reverse.pred 0) loaded = result (predicate ord t.reverse)

-- On a normal path the result comes from ordinary order on the two
-- integers. If the expression stops, neither comparison can run.
inductive ExchangeReady (c : Exchange.Change) (s : S) : Prop where
  | stop (z : S)
      (saved : run step c.saved s = z) (plain : run step c.expression s = z)
      (absorbs : ∀ op, step op z = z)
  | done (x y : Int) (output : Bool → S)
      (lhs : step c.test.call (run step c.saved s) = output (c.test.eval x y))
      (rhs : step c.test.flip.call (step c.literal (run step c.expression s)) =
        output (c.test.flip.eval y x))

theorem ExchangeReady.same {s : S} {q : Exchange.Change} (ready : ExchangeReady step q s) :
    run step (q.code false) s = run step (q.code true) s := by
  have one (x : Label) (z : S) : run step #[x] z = step x z := rfl
  have two (x y : Label) (z : S) : run step #[x,y] z = step y (step x z) := rfl
  simp only [Exchange.Change.code,Bool.false_eq_true,if_false,if_true,append,one,two]
  cases ready with
  | stop z left right absorbs => rw [left,right,absorbs,absorbs,absorbs]
  | done x y output left right => rw [left,right,Exchange.Relation.symmetric]

theorem NumericProtocol.same {s : S} {xs : Array Label} {t : Test}
    (ready : Nonempty (NumericProtocol step t (run step xs s))) :
    run step (Rule.number xs t).old s = run step (Rule.number xs t).new s := by
  obtain ⟨d⟩ := ready
  have two (x y : Label) (z : S) : run step #[x,y] z = step y (step x z) := rfl
  have push (ops : Array Label) (l : Label) (z : S) :
      run step (ops.push l) z = step l (run step ops z) := by simp [run]
  simp only [Rule.old,Rule.new,append,two,push]
  rw [d.push,d.op,d.pred]
  cases d.ord with
  | none => cases t <;> rfl
  | some o => cases o <;> cases t <;> rfl

-- Use the result of the same operand, including its world and log.
-- The intermediate program is reconstructed, never supplied as input.
theorem OrderTest.same {s : S} {q : OrderTest}
    (exchange : ExchangeReady step q.exchange s)
    (number : Nonempty (NumericProtocol step q.test (run step q.expression s))) :
    run step (Rule.orderTest q).old s = run step (Rule.orderTest q).new s := by
  have first := ExchangeReady.same step exchange
  rw [q.middle] at first
  exact first.trans (NumericProtocol.same step number)

-- The byte model applies to compatible operands with the same result
-- encoding and fresh mutable result. Intermediate allocations, method
-- tracing and resource exhaustion are outside this observation.

structure Strings where
  push : Bytes → S → S
  bytes : Label → Bytes
  literal : Label → Prop
  load : ∀ l s, literal l → step l s = push (bytes l) s
  frozen : ∀ l s, literal l → step (literalPart l) s = push (bytes l) s
  empty : ∀ e s, step (word "putobject" (atoms.size-1) e) s = push [] s
  identity : ∀ b s, run step convert (push b s) = push b s
  add : ∀ a b s, step (send "+" 1) (push b (push a s)) = push (a ++ b) s
  two : ∀ a b s, step (word "concatstrings" 2) (push b (push a s)) = push (a ++ b) s
  three : ∀ a b c s, step (word "concatstrings" 3) (push c (push b (push a s))) =
    push (a ++ (b ++ c)) s
  four : ∀ a b c d s, step (word "concatstrings" 4) (push d (push c (push b (push a s)))) =
    push (a ++ (b ++ (c ++ d))) s

-- Both names resolve to the same storage location or callable. Effects,
-- including exceptional exits, may depend on that target but not its name.
structure AliasProtocol (target : Alias) (s : S) where
  resolve : Bool → Nat
  access : Nat → S → S
  shared : resolve false = resolve true
  dispatch : ∀ b, step (target.label b) s = access (resolve b) s

-- Slice coordinates are elements for Array, characters for String.
-- none as a result denotes an out-of-range start. A valid start at
-- length returns an empty slice. Only inclusive ranges are admitted.
def sliceBounds (len : Nat) (start : Int) (stop : Option Int) : Option (Nat × Nat) :=
  let first := if start < 0 then len + start else start
  let limit : Int := match stop with
    | none => len
    | some i => min (len : Int) ((if i < 0 then len + i else i) + 1)
  if first < 0 || first > (len : Int) then none
  else some (first.toNat, (limit - first).toNat)

theorem same_slice (len : Nat) (start : Int) :
    sliceBounds len start (some (-1)) = sliceBounds len start none := by
  have h : min (len : Int) (((len : Int) + -1) + 1) = len := by omega
  simp [sliceBounds, h]

-- Constructing the ranges must have the same effects apart from the
-- endpoint, and [] must observe only the derived bounds. Neither follows
-- from a method name or the type of a literal in the instruction stream.
structure SliceProtocol (src : Slice) (s : S) where
  len : Nat
  start : Int
  rangeState : Option Int → S
  result : Option (Nat × Nat) → S
  closed : run step (src.range false) s = rangeState (some (-1))
  endless : run step (src.range true) s = rangeState none
  index : ∀ stop, stop = some (-1) ∨ stop = none →
    step (send "[]" 1) (rangeState stop) = result (sliceBounds len start stop)

-- The constructed Range and a frozen literal need not be the same
-- object, even when n = 0. Keep separate argument states. The result
-- of [] may include effects or exceptions but must be a function of
-- the selected position or slice on this receiver.
structure OffsetProtocol (q : Offsets.Change) (s : S) where
  size : Nat
  computed : S
  constant : S
  result : Option (Int × Int) → S
  old : run step q.oldArg s = computed
  new : step q.newArg s = constant
  dynamicIndex : step q.index computed = result (q.start.form.address size (size - (q.k : Int)))
  fixedIndex : step q.index constant = result (q.start.form.address size (-(q.k : Int)))

-- For the trailing form the expression runs above an additional empty
-- literal. Preserve its effects and the byte sequence it returns.
def Ready (s : S) : Rule → Prop
  | .interpolation q => Pieces.Ready step q
  | .offset q => q.start.form.uniform q.k ∧
    Nonempty (OffsetProtocol step q (run step q.receiver.first s))
  | .aliasRead target _ => Nonempty (AliasProtocol step target (run step target.inputs s))
  | .slice src => Nonempty (SliceProtocol step src s)
  | .exception load n => Nonempty (ExceptionProtocol step n (run step load s))
  | .number load t => Nonempty (NumericProtocol step t (run step load s))
  | .orderTest q => ExchangeReady step q.exchange s ∧
    Nonempty (NumericProtocol step q.test (run step q.expression s))
  | .exchange q =>
    Series.links Exchange.Change.emit q.before q.after q.changes ∧
    ∀ w ∈ q.changes, ExchangeReady step w.change (run step w.front s)
  | .reversed l e t => Nonempty (ReverseProtocol step l e t s)
  | .leading l v w =>
    ∃ d : Strings step, d.literal l ∧ (∀ x, w = some x → d.literal x) ∧ ∃ b s',
      run step v (d.push (d.bytes l) s) = d.push b (d.push (d.bytes l) s')
  | .trailing v l w =>
    ∃ d : Strings step, d.literal l ∧ ∃ b s',
      run step v s = d.push b s' ∧
      run step (v.modify 0 (fun x => {x with event := 0})) (d.push [] s) =
        d.push b (d.push [] s') ∧
      ∀ x, w = some x → ∃ c,
        step x (d.push (b ++ d.bytes l) s') = d.push c (d.push (b ++ d.bytes l) s') ∧
        step x (d.push (d.bytes l) (d.push b (d.push [] s'))) =
          d.push c (d.push (d.bytes l) (d.push b (d.push [] s')))

theorem local_sound (s : S) (r : Rule) (ok : Ready step s r) :
    run step r.old s = run step r.new s := by
  have single (x : Label) (z : S) : run step #[x] z = step x z := rfl
  have two (x y : Label) (z : S) : run step #[x,y] z = step y (step x z) := rfl
  have three (x y t : Label) (z : S) : run step #[x,y,t] z = step t (step y (step x z)) := rfl
  cases r with
  | interpolation q => exact Pieces.equivalent s ok
  | offset q =>
    obtain ⟨safe,⟨d⟩⟩ := ok
    have h := ((ArrayIndex.uniform_iff _ _).mp safe).2 d.size
    simp only [Rule.old,Rule.new,Offsets.Change.old,Offsets.Change.new,append,single]
    rw [d.old,d.new,d.dynamicIndex,d.fixedIndex,h]
  | aliasRead target back =>
    obtain ⟨d⟩ := ok
    cases back <;> simp only [Rule.old,Rule.new,append,single,d.dispatch,Bool.not_false,Bool.not_true,d.shared]
  | slice src =>
    obtain ⟨d⟩ := ok
    simp only [Rule.old,Rule.new,append,single,d.closed,d.endless]
    rw [d.index _ (.inl rfl),d.index _ (.inr rfl),same_slice]
  | exception load n =>
    obtain ⟨d⟩ := ok
    simp only [Rule.old,Rule.new,append,single,two]
    rw [d.constructor,d.indirect,d.identity,d.direct,d.factory]
  | number load t => exact NumericProtocol.same step ok
  | orderTest q => exact OrderTest.same step ok.1 ok.2
  | exchange g =>
    refine Series.compose step ok.1 ?_
    intro w mem
    have both := ExchangeReady.same step (ok.2 w mem)
    cases dir : w.change.back <;> simp [Exchange.Change.emit,dir,both]
  | reversed l e t =>
    obtain ⟨d⟩ := ok
    simp only [Rule.old,Rule.new,two,three]
    rw [d.readAfterZero,d.op,d.read,d.pred]
    cases d.ord with
    | none => cases t <;> rfl
    | some o => cases o <;> cases t <;> rfl
  | leading l v tail =>
    obtain ⟨d,lit,tailLit,b,s',eval⟩ := ok
    cases tail with
    | none =>
      simp only [Rule.old,Rule.new,append, single, d.load l s lit,d.frozen l _ lit,eval,d.identity]
      exact (d.add _ _ _).trans (d.two _ _ _).symm
    | some x =>
      have xl := tailLit x rfl
      simp only [Rule.old,Rule.new,append,single,d.load l s lit,d.frozen l _ lit,eval,d.identity,d.add]
      simp only [two]
      rw [d.load _ _ xl,d.add,d.frozen _ _ xl,d.three,List.append_assoc]
  | trailing v l tail =>
    obtain ⟨d,lit,b,s',eval,under,last⟩ := ok
    cases tail with
    | none =>
      simp only [Rule.old,Rule.new,append,single,two,d.empty,eval,under,d.load _ _ lit,d.identity,
        d.add,d.frozen l _ lit,d.three,List.nil_append]
      rfl
    | some x =>
      obtain ⟨c,one,other⟩ := last x rfl
      simp only [Rule.old,Rule.new,append,single,two,d.empty,eval,under,d.load _ _ lit,d.identity,
        d.add,d.frozen l _ lit,one,other,d.four,List.nil_append,List.append_assoc]

-- Relate the two actual instruction slices to the local execution theorem.
-- The precondition is about the state at entry, including the environment.
def Window (b : Body) (i n : Nat) := (labels b).extract i (i+n)

theorem validated {m args p a b e} (valid : validate m args p a b e) :
    e.rule.mode ∈ modes m args ∧ authorized args p a e.rule ∧
    ∀ s, Ready step s e.rule →
      run step (Window a e.start e.rule.old.size) s =
      run step (Window b e.start e.rule.new.size) s := by
  simp [validate, fits, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨mode,allowed⟩,old⟩,new⟩ := valid
  refine ⟨mode,allowed,?_⟩
  intro s ready
  unfold Window
  rw [old,new]
  exact local_sound step s e.rule ready

-- This witness includes all windows, including repeated edits in a method.
-- The common context is still required to match after the last collapse.
inductive Checked (m : Nat) (args : List String) (p : Pool) : Nat → Body → Body → Prop where
  | last {slack a b} : equivalent a b slack → Checked m args p slack a b
  | site {slack a b x y} (e : Edit) : e.rule.mode ∈ modes m args → authorized args p a e.rule →
    (∀ s, Ready step s e.rule →
      run step (Window a e.start e.rule.old.size) s =
      run step (Window b e.start e.rule.new.size) s) →
    e.left a = some x →
    collapse b e.start (e.start + e.rule.new.size) e.rule.mark = some y →
    Checked m args p (max slack e.rule.slack) x y → Checked m args p slack a b

  | identity {slack a b x y} (e : Identity.Edit) : e.check m args p a b →
    e.left a = some x → e.right b = some y →
    Checked m args p (max slack 1) x y → Checked m args p slack a b
  | skip {slack a b x y} (e : Fallthrough.Edit) : e.check m args p a b →
    e.left a = some x → e.right b = some y →
    Checked m args p (max slack 1) x y → Checked m args p slack a b
  | terminal {slack a b x y} (e : ReturnArm.Edit) : e.check a b →
    e.left a = some x → e.right b = some y →
    Checked m args p slack x y → Checked m args p slack a b
  | read {slack a b x y} (e : Reads.Edit) : e.check m args p a b →
    e.left a = some x → e.right b = some y →
    Checked m args p (max slack e.change.slack) x y → Checked m args p slack a b

  | observed {slack a b x y} (e : Predicate.SiteAt) : e.check m args p a b →
    (∀ v, e.change.source.admits v → e.change.same v) →
    collapse a e.start (e.start + e.old.length) e.change.consumer.mark = some x →
    collapse b e.start (e.start + e.new.length) e.change.consumer.mark = some y →
    Checked m args p (max slack 1) x y → Checked m args p slack a b

  | guarded {slack a b x y r kind} : Guard.allowed m kind → Guard.Evidence args p a b r kind →
    collapse a r.start r.left .guarded = some x →
    collapse b r.start r.right .guarded = some y →
    Checked m args p (max slack 1) x y → Checked m args p slack a b

theorem checked {m args p slack x y} (h : Corresponds m args p slack x y) : Checked step m args p slack x y := by
  induction h with
  | last eq => exact .last eq
  | identity t ok a b _ ih => exact .identity t ok a b ih
  | skip t ok a b _ ih => exact .skip t ok a b ih
  | terminal t ok a b _ ih => exact .terminal t ok a b ih
  | read t ok a b _ ih => exact .read t ok a b ih
  | observed t ok a b _ ih =>
    have valid := ok
    simp only [Predicate.SiteAt.check,Bool.and_eq_true] at valid
    exact .observed t ok (Predicate.checked valid.1.1.1).2 a b ih
  | guarded auth proof a b _ ih => exact .guarded auth proof a b ih
  | site ok a b _ ih =>
    obtain ⟨m,allowed,proof⟩ := validated step ok
    exact .site _ m allowed proof a b ih

theorem binary_windows {m args left right n} (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧
      a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies ∧
      ∀ i : Fin a.bodies.size, ∃ x y, a.bodies[i.val]? = some x ∧ b.bodies[i.val]? = some y ∧
        (x = y ∨ Checked step m args a.pool 0 x y) := by
  obtain ⟨a,b,l,pool,size,diff,all⟩ := binary ok
  refine ⟨a,b,l,pool,size,diff,?_⟩
  intro i
  obtain ⟨x,y,h,k,eq⟩ := all i
  exact ⟨x,y,h,k,eq.imp_right (fun pair => checked step pair.2)⟩

end Site
