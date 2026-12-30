import BodyIBF

/-! A single family of relocations for every frame in a binary pair.
    Unchanged bodies use identity. A missing body has no executable
    words, so an attempt to enter it produces an invalid execution. -/
namespace Site.Exec
open Flow Flow.Machine

def missing : Body := ⟨#[],⟨#[],.empty,#[],.empty,#[],.empty,#[],#[],#[]⟩,#[],0⟩
def atIndex (x : Image) (i : Nat) := x.bodies[i]?.getD missing

abbrev Maps := Nat → Plan

def links (w : Plan) : Links := if w.isEmpty then (· == ·) else link w

inductive Pair (m : Nat) (args : List String) (p : Pool) : Body → Body → Plan → Prop where
  | same {x} : Pair m args p x x []
  | changed {x y w} : Verified m args p x y w → Pair m args p x y w

structure LinkedImage (m : Nat) (args : List String) (a b : Image) (maps : Maps) : Prop where
  pool : a.pool = b.pool
  size : a.bodies.size = b.bodies.size
  bodies : ∀ i, Pair m args a.pool (atIndex a i) (atIndex b i) (maps i)

variable {m : Nat} {args : List String} {a b : Image} {p : Pool} {x y : Body} {w : Plan}
  {H : Type} {rt : Services H}

def plans (m : Nat) (args : List String) (a b : Image) : Maps :=
  fun i => selected m args a.pool (atIndex a i) (atIndex b i)

theorem linked_certificates (ev : Evidence m args a b)
    (all : ∀ i : Fin a.bodies.size, Certified m args a b i) :
    LinkedImage m args a b (plans m args a b) := by
  refine ⟨ev.1,ev.2.1,?_⟩
  unfold plans
  ·
    intro i
    by_cases hi : i < a.bodies.size
    · obtain ⟨x,y,ha,hb,_,rel⟩ := all ⟨i,hi⟩
      simp only [atIndex,ha,hb,Option.getD_some]
      rcases rel with rfl | h
      · simp only [selected,if_true]; exact .same
      · exact .changed h
    · have hb : ¬ i < b.bodies.size := ev.2.1 ▸ hi
      simp only [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt hi),
        Array.getElem?_eq_none (Nat.le_of_not_lt hb)]
      simp only [selected,if_true]; exact .same

theorem linked_image {left right : IBF.Input} {n : Nat}
    (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧
      LinkedImage m args a b (plans m args a b) := by
  obtain ⟨_,a,b,l,ev,all⟩ := binary ok
  exact ⟨a,b,l,linked_certificates ev all⟩

-- Any numeric rule in an accepted pair that depends on the file
-- restriction has a witness on the corresponding uncollapsed bodies.
theorem file_number_binary {left right : IBF.Input} {n : Nat}
    (ok : verify m args left right = .ok (some n))
    (read : readPair args left right = .ok (some (a,b)))
    {i first u v : Nat} {t : Point} {rule : Rule}
    (mem : t ∈ plans m args a b i) (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    a.pool = b.pool ∧ ∃ l file name,
      FileNumber.Witness args a.pool (atIndex a i) (atIndex b i) rule l file name := by
  obtain ⟨x,y,same,h⟩ := linked_image ok
  rw [read] at same
  cases same
  refine ⟨h.pool,?_⟩
  have each {x y : Body} {w : Plan} (pair : Pair m args a.pool x y w)
      (member : t ∈ w) (needed : FileNumber.independent args a.pool x rule = false) : ∃ l file name,
      FileNumber.Witness args a.pool x y rule l file name := by
    cases pair with
    | same => contradiction
    | changed verified =>
      have check := verified.checked
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at check
      exact file_number_at (check.2 t member) part needed
  exact each (h.bodies i) mem only

theorem block_bodies {left right : IBF.Input} {n : Nat}
    (ok : verify m args left right = .ok (some n))
    (l : readPair args left right = .ok (some (a,b)))
    (i : Fin a.bodies.size) {t : Point} {root j : Nat}
    (mem : t ∈ plans m args a b i.val) (ref : Blocks.child t.part = some root)
    (inside : Blocks.Inside a root j ∨ Blocks.Inside b root j) :
    Blocks.parent a root = some i.val ∧
    (a.bodies[root]? >>= (·.frame.metadata[0]?)) = some 2 ∧
    ∃ body, a.bodies[j]? = some body ∧ b.bodies[j]? = some body := by
  obtain ⟨_,a',b',ha,_,all⟩ := binary ok
  rw [l] at ha
  cases ha
  obtain ⟨x,y,ua,ub,blocks,_⟩ := all i
  simp only [plans,atIndex,ua,ub,Option.getD_some] at mem
  exact Blocks.subtree blocks mem ref inside

theorem Rows.refl (xs : List Handler) : Rows (· == ·) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl,rfl,rfl,by simp⟩ ih

theorem Aligned.refl (c : Cursor H) : Aligned (· == ·) c c := by
  obtain ⟨place,log⟩ := c
  cases place with
  | done => exact .done
  | pc => exact .pc (by simp)
  | trap => exact .trap (Rows.refl _)

theorem Verified.links_eq (v : Verified m args p x y w) : links w = link w := by
  cases w with
  | nil => exact False.elim (by simpa [link] using v.main)
  | cons => rfl

theorem Pair.entry (h : Pair m args p x y w) : links w 0 0 := by
  cases h with
  | same => rfl
  | changed v => rw [v.links_eq]; exact v.main

theorem Pair.optional (h : Pair m args p x y w) :
    (entries x).length = (entries y).length ∧
      ∀ xy ∈ (entries x).zip (entries y), links w xy.1 xy.2 := by
  cases h with
  | same =>
    refine ⟨rfl,?_⟩
    intro xy member
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
    simp [links]
  | changed v => rw [v.links_eq]; exact ⟨v.arity,v.optional⟩

theorem Pair.closed (h : Pair m args p x y w) : Closed (links w) x y := by
  cases h with
  | same =>
    intro i j eq
    simp [links] at eq
    subst j
    exact Rows.refl _
  | changed v =>
    rw [v.links_eq]
    have ok := v.checked
    simp only [validate,Bool.and_eq_true] at ok
    exact Exec.closed ok.1.2

theorem Pair.signature_eq (h : Pair m args p x y w) : signature x = signature y := by
  cases h with
  | same => rfl
  | changed v =>
    have ok := v.checked
    simp only [validate,Bool.and_eq_true] at ok
    exact same_signature ok.1.1

-- Stack entry and return depend only on the calling convention and
-- the relation on handler continuations. A proof for the instructions
-- between those PCs is supplied separately by each simulation.
structure FrameMap (x y : Body) (w : Plan) : Prop where
  entry : links w 0 0
  optional : (entries x).length = (entries y).length ∧
    ∀ xy ∈ (entries x).zip (entries y), links w xy.1 xy.2
  closed : Closed (links w) x y
  signature_eq : signature x = signature y

structure Connections (a b : Image) (maps : Maps) : Prop where
  pool : a.pool = b.pool
  size : a.bodies.size = b.bodies.size
  bodies : ∀ i, FrameMap (atIndex a i) (atIndex b i) (maps i)

theorem Pair.frameMap (h : Pair m args p x y w) : FrameMap x y w :=
  ⟨h.entry,h.optional,h.closed,h.signature_eq⟩

theorem LinkedImage.connections (h : LinkedImage m args a b maps) : Connections a b maps :=
  ⟨h.pool,h.size,fun i => (h.bodies i).frameMap⟩

theorem Pair.transit (h : Pair m args p x y w) {i j : Nat} (cor : links w i j)
    {s : State H} {log : History} {allow : Label → Bool}
    (need : ∀ t ∈ w, t.x = i → Need args p rt.vm s log t.part ∧ localOnly allow t.part) :
    Transit p rt x y (links w) allow i j s log := by
  cases h with
  | same =>
    simp [links] at cor
    subst j
    cases here : fetch x i with
    | none => exact .missing here here
    | some op => exact .shared here here rfl (by cases op.dest <;> simp [targets,links]) (by simp [links])
  | changed v =>
    rw [v.links_eq] at cor ⊢
    obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp cor
    have ok := v.checked
    simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨premises,pass⟩ := need t mem rfl
    exact point (Exec.closed ok.1.2) (ok.2 t mem) premises pass

end Site.Exec
