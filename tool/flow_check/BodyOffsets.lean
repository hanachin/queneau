import BodyReadFrame
import BodyExchange

/-! Ordinary array semantics. A successful, silent measurement returns
    the current length. Subtraction uses signed integers. A private
    Range may have a different identity from the frozen constant.
    Selection depends on the receiver, form and resolved address.
    A failure of the first receiver evaluation is always preserved. -/
namespace Site.Exec.Stack.Indexing
open Flow Flow.Machine Site.Offsets

variable {H : Type} {p : Pool} {vm : Runtime H} {s : State H} {log : History}
  {q : Change} {args : List String} {a : Body}

def dynamic (make : Int → Int → Bool → Value) : ArrayIndex.Form → Int → Value
  | .item,x => .integer x
  | .range i b,x => make i x b

def Constant (p : Pool) (form : ArrayIndex.Form) (x : Int) (v : Value) :=
  ∃ id, decode p id = some (form,x) ∧ Machine.literal p id = some v

abbrev Reply (H : Type) := Except (Result H) (State H)

-- 'make' is unobservable except via the subsequent []. This excludes
-- exceptional allocation, redefined comparison, hooks and escaped ranges.
structure Protocol (p : Pool) (vm : Runtime H) where
  eligible : Value → Prop
  length : H → Value → Nat
  make : Int → Int → Bool → Value
  select : Value → ArrayIndex.Form → Option (Int × Int) → State H → Reply H
  size : ∀ l v s, measure p l → eligible v →
    vm.primitive p l (put s v) = .ok (put s (.integer (length s.world v)))
  subtract : ∀ l (n k : Nat) s, Offsets.minus p l → 0 < k →
    vm.primitive p l (put (put s (.integer n)) (.integer k)) = .ok (put s (.integer (n - (k : Int))))
  create : ∀ i x b s, vm.primitive p (Offsets.range b) (put (put s (.integer i)) (.integer x)) =
    .ok (put s (make i x b))
  index : ∀ l r v form x s, l = send "[]" 1 ∨ l = send "[]" 1 20 → eligible r →
    v = dynamic make form x ∨ Constant p form x v →
    vm.primitive p l (put (put s r) v) = select r form (form.address (length s.world r) x) s

def finish (log : History) : Reply H → Batch H
  | .ok u => .live u log
  | .error r => .stop r log

private theorem literal_value {id : Nat} {f : ArrayIndex.Form} {x : Int}
    (found : decode p id = some (f,x)) : ∃ v, Machine.literal p id = some v := by
  cases h : Machine.literal p id with
  | none => simp [decode,h] at found
  | some v => exact ⟨v,rfl⟩

private theorem push {l : Label} {x : Int} (found : Exchange.immediate p l = some x) :
    scalar p vm l (.live s log) = .live (put s (.integer x)) log := by
  simpa using Integers.push (vm := vm) found l.event s log

private theorem measure_step (d : Protocol p vm) {l : Label} (ok : measure p l)
    {r : Value} (typed : d.eligible r) :
    scalar p vm l (.live (put s r) log) = .live (put s (.integer (d.length s.world r))) log := by
  have op : ∀ t, Machine.advance p vm l t = (false,applyEffect (vm.primitive p l t)) := by
    unfold Offsets.measure at ok
    simp only [Id.run] at ok
    split at ok <;> first | contradiction | exact fun _ => rfl
  simp [scalar,step,op,d.size l r s ok typed,applyEffect,record]

private theorem subtract_step (d : Protocol p vm) {l : Label} (ok : Offsets.minus p l)
    (n k : Nat) (pos : 0 < k) :
    scalar p vm l (.live (put (put s (.integer n)) (.integer k)) log) =
      .live (put s (.integer (n - (k : Int)))) log := by
  have op : ∀ t, Machine.advance p vm l t = (false,applyEffect (vm.primitive p l t)) := by
    unfold Offsets.minus at ok
    simp only [Id.run] at ok
    split at ok <;> first | contradiction | exact fun _ => rfl
  simp [scalar,step,op,d.subtract l n k s ok pos,applyEffect,record]

def first (s : State H) : Start → State H
  | .item => s
  | .range _ i _ => put s (.integer i)

private theorem load_start {src : Start} (ok : src.matches p) :
    Site.run (scalar p vm) src.before (.live s log) = .live (first s src) log := by
  cases src with
  | item => rfl
  | range l i b =>
    simp [Start.matches] at ok
    exact push ok.2

private theorem close_range (d : Protocol p vm) (src : Start) (x : Int) :
    Site.run (scalar p vm) src.after (.live (put (first s src) (.integer x)) log) =
      .live (put s (dynamic d.make src.form x)) log := by
  cases src with
  | item => rfl
  | range l i b =>
    change scalar p vm (Offsets.range b) (.live (put (put s (.integer i)) (.integer x)) _) = _
    have op : ∀ t, Machine.advance p vm (Offsets.range b) t =
        (false,applyEffect (vm.primitive p (Offsets.range b) t)) := fun _ => rfl
    simp [scalar,step,op,d.create,applyEffect,record,dynamic,Start.form]

private theorem indexed (d : Protocol p vm) {l : Label} (ok : l = send "[]" 1 ∨ l = send "[]" 1 20)
    {r v : Value} {form : ArrayIndex.Form} {x : Int} (typed : d.eligible r)
    (arg : v = dynamic d.make form x ∨ Constant p form x v) :
    scalar p vm l (.live (put (put s r) v) log) =
      finish log (d.select r form (form.address (d.length s.world r) x) s) := by
  have op : ∀ t, Machine.advance p vm l t = (false,applyEffect (vm.primitive p l t)) := by
    rcases ok with rfl|rfl <;> exact fun _ => rfl
  simp only [scalar,step,op,d.index _ _ _ _ _ _ ok typed arg]
  cases d.select r form (form.address (d.length s.world r) x) s <;> rfl

theorem observed (d : Protocol p vm) (read : Replay.Frame.Laws args p a vm)
    (ok : q.valid args p a) (typed : ∀ v, Site.run (scalar p vm) q.receiver.first (.live s log) =
      .live (put s v) log → d.eligible v) :
    Ready (scalar p vm) (.live s log) (.offset q) := by
  have parts := Offsets.selected ok
  refine ⟨(Bool.and_eq_true_iff.mp ok).2,?_⟩
  cases outcome : Site.run (scalar p vm) q.receiver.first (.live s log) with
  | stop e h =>
    refine ⟨⟨0,.stop e h,.stop e h,fun _ => .stop e h,?_,rfl,rfl,rfl⟩⟩
    simpa [along,Site.run] using stopped p vm q.oldArg.toList e h
  | live t hist =>
    obtain ⟨v,rfl,h,replay⟩ := Replay.Frame.replay read parts.2.1 outcome
    subst hist
    have eligible := typed v outcome
    have fields := parts.1
    simp only [Change.operands,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fields
    obtain ⟨⟨⟨⟨⟨⟨len,minus⟩,index⟩,start⟩,_⟩,count⟩,decoded⟩ := fields
    have pos := ((ArrayIndex.uniform_iff _ _).mp (Bool.and_eq_true_iff.mp ok).2).1
    obtain ⟨w,loaded⟩ := literal_value decoded
    let n := d.length s.world v
    let old := dynamic d.make q.start.form (n - (q.k : Int))
    let observed := fun addr => finish log (d.select v q.start.form addr s)
    refine ⟨⟨n,.live (put (put s v) old) log,.live (put (put s v) w) log,observed,?_,?_,
      indexed d index eligible (.inl rfl),indexed d index eligible (.inr ⟨q.argument,decoded,loaded⟩)⟩⟩
    · let saved := first (put s v) q.start
      have base : Replay.Frame.onStack s saved.stack = saved := by
        unfold saved
        cases q.start <;> rfl
      have again := replay saved.stack
      rw [base] at again
      have arithmetic : Site.run (scalar p vm) #[q.lengthOp,q.amount,q.subtract] (.live (put saved v) log) =
          .live (put saved (.integer (n - (q.k : Int)))) log := by
        change scalar _ _ q.subtract (scalar _ _ q.amount (scalar _ _ q.lengthOp _)) = _
        rw [measure_step d len eligible,push count,subtract_step d minus _ _ pos]
        unfold saved
        cases q.start <;> rfl
      simp only [Change.oldArg,append]
      rw [load_start start,again,arithmetic]
      exact close_range d q.start _
    · exact Replay.inert (l := q.newArg) loaded

end Site.Exec.Stack.Indexing
