import BodyDestructure

/-! A packed literal followed immediately by expandarray. The load is
    not assumed to succeed. On normal return its elements are taken
    from the shared IBF pool. Prove the selected value by following
    every predecessor of the expansion, including implicit nil padding. -/
namespace Site.Exec.Stack.Unpack
open Flow Flow.Machine Local Origin

structure Packed where
  opcode : String
  index : Nat
  event : Nat
  items : List Value
  deriving DecidableEq

def Packed.op (q : Packed) := word q.opcode q.index q.event

def Packed.value (q : Packed) (f : Field) :=
  element (f.form.values q.items) (f.index - f.form.start)

def packed (p : Pool) (b : Body) (f : Field) : Option Packed := do
  guard (f.form.restAt != some f.index)
  let ⟨op,e,[.word id]⟩ := (← before b f.first).label | none
  guard (op == "putobject" || op == "duparray")
  let q := Packed.mk op id e (← Site.Pieces.Elements.members p id)
  guard (preceding b (fun _ => true) [q.op] f.first)
  return q

-- No postcondition on failed allocation. The array need not have
-- the same identity as the template.
def Packed.Loads (p : Pool) (vm : Runtime H) (arrays : Arrays H) (q : Packed) :=
  ∀ s k t, (step p vm q.op s).2 = .take k t → Input arrays t = some q.items

def Packed.Premise (p : Pool) (vm : Runtime H) (P : Value → Prop) (f : Field) (q : Packed) :=
  P (q.value f) ∧ ∃ arrays, q.Loads p vm arrays ∧ Expands p vm arrays f.form

variable {a : Image} {host : Host H} {initial : Process H} {i : Nat}
  {P : Value → Prop} {q : Packed} {f : Field}

theorem packed_value (ok : packed a.pool (atIndex a i) f = some q)
    (init : Started a initial) (calls : Scope.Opaque a host)
    (data : q.Premise a.pool (host.vm i) P f) :
    Known a host initial i P f := by
  simp [packed,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨notRest,op,_,rest⟩ := ok
  split at rest
  · rename_i _ _ _ _
    simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_,xs,_,prev,rfl⟩ := rest
    obtain ⟨holds,arrays,copy,expand⟩ := data
    refine ⟨arrays,expand,?_⟩
    intro s here k t go ys input v out
    rw [← calls i] at prev
    cases past init here prev with
    | step _ _ made _ =>
      rw [copy _ _ _ made] at input
      cases input
      simp [Form.output,notRest] at out
      exact out.symm ▸ holds
  · contradiction

end Site.Exec.Stack.Unpack
