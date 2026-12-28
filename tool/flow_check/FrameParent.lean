import FrameCheck

/-! Resolve a moved WC_1 read and the retained store immediately after
    it. Match the owner, source slot, local write and final destination
    in both images. No global property of a Ruby variable is inferred. -/
namespace Site.Exec.Frames
open Flow

namespace Parent

-- Lexical addresses. The stored IDs are original literal numbers, not
-- a guess based on the source spelling or Ruby's printing of the ISeq.
structure Store where
  parent : Bool
  slot : Nat
  deriving DecidableEq, Repr

structure Address where
  owner : Nat
  readName : Nat
  localName : Nat
  dest : Store
  destName : Nat
  deriving DecidableEq, Repr

def Store.label (s : Store) :=
  word (if s.parent then "setlocal_WC_1" else "setlocal_WC_0") (s.slot+3)

def destination (b : Body) (pc : Nat) : Option Store := do
  match (← fetch b pc).label with
  | ⟨"setlocal_WC_0",0,[.word (n+3)]⟩ => some ⟨false,n⟩
  | ⟨"setlocal_WC_1",0,[.word (n+3)]⟩ => some ⟨true,n⟩
  | _ => none

def name (ids : Array Nat) (n : Nat) := ids[ids.size-(n+1)]?

def occupies (p : Pool) (ids : Array Nat) (n id : Nat) : Bool :=
  decide (n < ids.size ∧ name ids n = some id) && (sym p id).isSome

def creates (i : Nat) (op : Op) : Bool :=
  match op.label with
  | ⟨"send",_,[.call (_+1) ..,.word ref]⟩ => ref == i+1
  | _ => false

-- The IBF capture flags are Qfalse (0) or Qtrue (20) on this MRI.
-- Permit a read of a variable that is also written on some other path.
-- Require a writable capture at an actual write to the parent.
def capture (b : Body) (id : Nat) (write : Bool) :=
  let pairs := b.frame.captures.filter (fun pair => pair.1 == id)
  decide (pairs = #[(id,20)] ∨ (write = false ∧ pairs = #[(id,0)]))

def localsFor (b : Body) (d : Store) :=
  if d.parent then b.outer else b.frame.locals

-- Only a block whose immediate parent is the defining method. Frames
-- such as ensure children, nested blocks, eval or a detached owner are
-- outside this check, even if they happen to use the same slot numbers.
def owns (a : Image) (i owner : Nat) :=
  let c := atIndex a i
  let p := atIndex a owner
  decide (owner < i ∧ i < a.bodies.size ∧ c.frame.metadata[0]? = some 2 ∧
    c.frame.metadata[11]? = some (owner+1) ∧ c.frame.metadata[12]? = some (owner+1) ∧
    p.frame.metadata[0]? = some 1 ∧ p.frame.metadata[12]? = some (owner+1) ∧
    c.outer = p.frame.locals ∧ (p.code.filter (creates i)).size = 1)

def valid (a : Image) (i pc read write : Nat) (e : Address) :=
  let b := atIndex a i
  owns a i e.owner &&
    occupies a.pool b.outer read e.readName && capture b e.readName false &&
    occupies a.pool b.frame.locals write e.localName &&
    decide (fetch b pc = some ⟨e.dest.label,pc,none⟩) &&
    occupies a.pool (localsFor b e.dest) e.dest.slot e.destName &&
    (!e.dest.parent || capture b e.destName true)

def find (a : Image) (i pc read write : Nat) : Option Address := do
  let b := atIndex a i
  let some (owner+1) := b.frame.metadata[11]? | none
  let dest ← destination b pc
  return ⟨owner,← name b.outer read,← name b.frame.locals write,dest,← name (localsFor b dest) dest.slot⟩

def checked (a b : Image) (i : Nat) (t : Span) :=
  match t.change with
  | .shift _ (.parent n) k =>
    (find a i t.u n k).any fun e => valid a i t.u n k e && valid b i t.v n k e
  | _ => true

variable {a b : Image} {i pc n k : Nat} {t : Span} {e : Address}

theorem owner (h : owns a i e.owner) :
    e.owner < i ∧ i < a.bodies.size ∧
    (atIndex a i).frame.metadata[11]? = some (e.owner+1) ∧
    (atIndex a i).outer = (atIndex a e.owner).frame.locals ∧
    ((atIndex a e.owner).code.filter (creates i)).size = 1 := by
  simp only [owns,decide_eq_true_eq] at h
  obtain ⟨idx,size,_,ref,_,_,_,ids,unique⟩ := h
  exact ⟨idx,size,ref,ids,unique⟩

theorem addresses (h : valid a i pc n k e) :
    let child := atIndex a i
    let parent := atIndex a e.owner
    owns a i e.owner ∧ occupies a.pool parent.frame.locals n e.readName ∧
      capture child e.readName false ∧ occupies a.pool child.frame.locals k e.localName ∧
      fetch child pc = some ⟨e.dest.label,pc,none⟩ ∧
      occupies a.pool (if e.dest.parent then parent.frame.locals else child.frame.locals) e.dest.slot e.destName ∧
      (e.dest.parent → capture child e.destName true) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨parent,read⟩,captured⟩,write⟩,next⟩,dest⟩,flag⟩ := h
  have eq := (owner parent).2.2.2.1
  unfold localsFor at dest
  rw [eq] at read dest
  exact ⟨parent,read,captured,write,next,dest,fun yes => by simpa [yes] using flag⟩

theorem same (h : checked a b i t) {l : Bool} (m : t.change = .shift l (.parent n) k) :
    ∃ addr, valid a i t.u n k addr ∧ valid b i t.v n k addr := by
  simp only [checked,m] at h
  cases found : find a i t.u n k with
  | none => simp [found] at h
  | some addr => exact ⟨addr,by simpa [found] using h⟩

end Parent
end Site.Exec.Frames
