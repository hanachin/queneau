import BodyArrayText

/-! One obligation per primitive. A constant conversion may create a
    private string but cannot change visible state. The final operation
    can fail, mutate external state or allocate a fresh object. -/
namespace Site.Exec.Stack.Interpolation
open Flow Flow.Machine

variable {H : Type} {d : Strings H} {p : Pool} {vm : Runtime H} {q : Pieces.Change}

def selected (q : Pieces.Change) := q.before ++ q.after.parts

structure Primitive (d : Strings H) (p : Pool) (vm : Runtime H) (q : Pieces.Change) : Prop where
  arrays : ∀ xs l bs, .array xs l bs ∈ selected q → Nonempty (Arrays d p vm)
  literal : ∀ l bs, .text l bs ∈ selected q → ∀ v, Pieces.frozen p l = some (v,bs) → d.fixed v = some bs
  convert : ∀ l bs, .render l bs ∈ selected q → ∀ v, Pieces.value p l = some v →
    Pieces.display p v = some bs → ∀ s, ∃ w,
      vm.primitive p Text.convertTop (put s v) = .ok (put s w) ∧ d.fixed w = some bs
  select : ∀ s v w bs, d.fixed w = some bs →
    vm.primitive p (plain "anytostring") (put (put s v) w) = .ok (put s w)
  concat : ∀ s (vs : List Value), vs.length ≥ 2 →
    vm.primitive p (word "concatstrings" vs.length) (Text.view s vs) =
      Text.response (d.allocate (vs.flatMap (expand d)) s)
  copy : ∀ l bs, q.after = .duplicate l bs → Pieces.copy p l = some bs → ∀ s,
    vm.primitive p l s = Text.response (d.allocate (bs.map Sum.inl) s)

theorem literal (ops : Primitive d p vm q) {l : Label} {bs : Bytes}
    (used : .text l bs ∈ selected q) (good : Pieces.Part.valid p (.text l bs)) (s : State H) (log : History) :
    ∃ v, d.fixed v = some bs ∧ Site.run (scalar p vm) #[l] (.live s log) = .live (put s v) log := by
  simp [Pieces.Part.valid,Option.map_eq_some_iff] at good
  obtain ⟨v,h⟩ := good
  exact ⟨v,ops.literal _ _ used v h,(Text.push_literal h).2.2 vm s log⟩

theorem render (ops : Primitive d p vm q) {l : Label} {bs : Bytes}
    (used : .render l bs ∈ selected q) (good : Pieces.Part.valid p (.render l bs))
    (s : State H) (log : History) :
    ∃ w, d.fixed w = some bs ∧
      Site.run (scalar p vm) (#[l] ++ convert) (.live s log) = .live (put s w) log := by
  simp [Pieces.Part.valid,Pieces.rendered,Option.bind_eq_some_iff] at good
  obtain ⟨v,read,display⟩ := good
  obtain ⟨w,coerce,known⟩ := ops.convert _ _ used v read display (put s v)
  have choose := ops.select s v w _ known
  refine ⟨w,known,?_⟩
  rw [Site.append]
  have init : Site.run (scalar p vm) #[l] (.live s log) = .live (put s v) log := load read s log
  rw [init]
  exact Text.converted coerce choose log

theorem array (ops : Primitive d p vm q) {xs : List Label} {l : Label} {bs : Bytes}
    (used : .array xs l bs ∈ selected q) (good : Pieces.Part.valid p (.array xs l bs))
    (s : State H) (log : History) :
    ∃ w, d.fixed w = some bs ∧
      Site.run (scalar p vm) (xs.toArray ++ #[l] ++ convert) (.live s log) = .live (put s w) log := by
  obtain ⟨a⟩ := ops.arrays _ _ _ used
  simp only [Pieces.Part.valid,decide_eq_true_eq] at good
  obtain ⟨v,vs,parts,ran,contents,look,rfl⟩ := a.create good s log
  obtain ⟨w,coerce,known⟩ := a.convert v vs parts contents look (put s v)
  refine ⟨w,known,?_⟩
  rw [Site.append,ran]
  exact Text.converted coerce (ops.select s v w _ known) log

theorem allocate {x : State H} {l : Label} {xs : List Atom} {s : State H}
    (call : vm.primitive p l x = Text.response (d.allocate xs s))
    (external : Flow.Machine.advance p vm l x = (false,applyEffect (vm.primitive p l x))) (log : History) :
    scalar p vm l (.live x log) = output d s log xs := by
  cases h : d.allocate xs s <;> simp [scalar,step,external,call,h,output,Text.response,applyEffect,record]

theorem concat (ops : Primitive d p vm q) {m : Stream H} {n : Nat} {x : Batch H}
    (limit : n ≥ 2) (base : holds d n m x) :
    scalar p vm (word "concatstrings" n) x = finish d m := by
  cases m with
  | stop r log =>
    change x = .stop r log at base
    subst x
    rfl
  | live s log xs =>
    obtain ⟨vs,rfl,rfl,rfl⟩ := base
    exact allocate (ops.concat s vs limit) rfl log

theorem duplicate (ops : Primitive d p vm q) {l : Label} {bs : Bytes}
    (used : q.after = .duplicate l bs) (good : Pieces.copy p l = some bs) (x : Batch H) :
    scalar p vm l x = finish d (appendBytes bs (start x)) := by
  cases x with
  | stop => rfl
  | live s log =>
    have name : l.opcode = "dupstring" := by
      simp [Pieces.copy,guard,Option.bind_eq_some_iff] at good
      exact good.1
    refine allocate (ops.copy l bs used good s) ?_ log
    cases l
    simp only at name
    subst_vars
    rfl

end Site.Exec.Stack.Interpolation
