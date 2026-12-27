import BodyDestructure

/-! Execute an array-valued expandarray in a common runtime. The image
    checker only needs the relation Form.output. Prove it from a
    separate list implementation including padding, rest allocation,
    and trailing groups. The allocator may fail. -/
namespace Site.Exec.Stack.Unpack.Model
open Flow Flow.Machine

def copy (xs : List Value) (n : Nat) :=
  xs.take n ++ List.replicate (n-xs.length) Value.nil

def layout (d : Form) (xs : List Value) (id : Nat) :=
  let front := copy xs d.width
  let back := copy (xs.drop (xs.length-d.width)) d.width
  match d.flags with
  | 0 => front
  | 1 => front ++ [Value.ref id]
  | 2 => back
  | _ => .ref id :: back

def remainder (d : Form) (xs : List Value) :=
  if d.flags == 1 then xs.drop d.width else xs.take (xs.length-d.width)

variable {H : Type} {n j k : Nat} {d : Form} {xs : List Value} {s t : State H} {p : Pool}

@[simp] theorem length_copy : (copy xs n).length = n := by
  simp [copy]
  omega

theorem copy_at (bound : j < n) : (copy xs n)[j]? = some (element xs j) := by
  by_cases small : j < xs.length
  · rw [copy,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt bound]
    simp [element,List.getElem?_eq_getElem small]
  · rw [copy,List.getElem?_append_right (by simp; omega),List.getElem?_replicate]
    simp [element,List.getElem?_eq_none (by omega : xs.length ≤ j),show j - min n xs.length < n - xs.length by omega]

theorem layout_size (id : Nat) (xs : List Value) (ok : d.flags ≤ 3) :
    (layout d xs id).length = d.size := by
  obtain ⟨n,f,e⟩ := d
  change f ≤ 3 at ok
  have cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp [layout,Form.size]

theorem layout_correct (id : Nat) (xs : List Value) (ok : d.flags ≤ 3) (bound : j < d.size) :
    ∃ v, (layout d xs id)[j]? = some v ∧ d.output j xs v := by
  obtain ⟨n,f,e⟩ := d
  change f ≤ 3 at ok
  have cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp [Form.size] at bound
  · exact ⟨_,copy_at bound,by simp [Form.output,Form.restAt,Form.start,Form.values]⟩
  · by_cases last : j = n
    · subst j
      refine ⟨.ref id,?_,?_⟩
      · simp [layout]
      · simp [Form.output,Form.restAt]
    · have lt : j < n := by omega
      simp [layout,List.getElem?_append_left (show j < (copy xs n).length by simpa),copy_at lt,
        Form.output,Form.restAt,Form.start,Form.values,Ne.symm last]
  · refine ⟨_,copy_at (xs := xs.drop (xs.length-n)) bound,?_⟩
    simp [Form.output,Form.restAt,Form.start,Form.values]
  · cases j with
    | zero => exact ⟨.ref id,rfl,by simp [Form.output,Form.restAt]⟩
    | succ j =>
      simp [layout,copy_at (show j < n by omega),Form.output,Form.restAt,Form.start,Form.values]

-- Arrays depend on the state at expansion. Memory used by the rest
-- array can be distinct on every call. Invalid inputs are outside the
-- array-valued model, in particular user-defined to_ary is external.
structure Store (H : Type) where
  arrays : Arrays H
  allocate : H → List Value → Except (Result H) (Nat × H)

def extra (m : Store H) (f : Form) (h : H) (xs : List Value) :=
  if f.flags % 2 == 1 then m.allocate h (remainder f xs) else .ok (0,h)

def execute (m : Store H) (f : Form) (s : State H) : Except (Result H) (State H) :=
  match Input m.arrays s with
  | none => .error .invalid
  | some xs => (extra m f s.world xs).map fun (id,h) =>
      {s with world := h, stack := layout f xs id ++ s.stack.drop 1}

def Coherent (m : Store H) :=
  ∀ h xs id h', m.allocate h xs = .ok (id,h') → m.arrays h' (.ref id) = some xs

-- A concrete heap, with runtime identities disjoint from constants
-- below an arbitrary base index. Allocation only extends the heap.
def memory (base : Nat) : Store (Array (List Value)) where
  arrays h
    | .ref id => if base ≤ id then h[id-base]? else none
    | _ => none
  allocate h xs := .ok (h.size+base,h.push xs)

theorem coherent (base : Nat) : Coherent (memory base) := by
  intro h xs id h' alloc
  simp [memory] at alloc
  obtain ⟨rfl,rfl⟩ := alloc
  simp [memory]

def splat (m : Store H) (p : Pool) (id : Nat) (s : State H) : Except (Result H) (State H) :=
  match literal p id with
  | some (.bool false) => .ok s
  | some (.bool true) =>
    match Input m.arrays s with
    | none => .error .invalid
    | some xs => (m.allocate s.world xs).map fun (newId,h) =>
      {s with world := h, stack := .ref newId :: s.stack.drop 1}
  | _ => .error .invalid

def install (m : Store H) (base : Runtime H) :=
  {base with primitive := fun p l s =>
    match decode l with
    | some d => execute m d s
    | none => match l with
      | ⟨"splatarray",_,[.word id]⟩ => splat m p id s
      | _ => base.primitive p l s}

theorem expands (m : Store H) (base : Runtime H) (ok : d.flags ≤ 3) :
    Expands p (install m base) m.arrays d := by
  intro u idx v move
  change applyEffect ((install m base).primitive p d.op u) = Action.take idx v at move
  have op : decode d.op = some d := by simp [decode,Form.op,ok]
  simp only [install,op,execute] at move
  cases input : Input m.arrays u with
  | none => simp [input,applyEffect] at move
  | some xs =>
    cases alloc : extra m d u.world xs with
    | error e => simp [input,alloc,applyEffect,Except.map] at move
    | ok pair =>
      obtain ⟨id,h⟩ := pair
      simp [input,alloc,applyEffect,Except.map] at move
      obtain ⟨rfl,rfl⟩ := move
      refine ⟨xs,rfl,?_⟩
      intro j bound
      obtain ⟨z,read,out⟩ := layout_correct id xs ok bound
      refine ⟨z,?_,out⟩
      exact (List.getElem?_append_left (by rw [layout_size id xs ok];exact bound)).trans read

end Site.Exec.Stack.Unpack.Model
