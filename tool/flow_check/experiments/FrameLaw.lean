import experiments.FrameVM

/-! Check the runtime hypotheses for the actual MRI fixtures. The
    proofs quantify over all integers, histories and fault schedules.
    Matching this particular VM to MRI remains an empirical test. -/
namespace FrameCheck
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

def names (p : Site.Pool) :=
  sym p 2 == some "==" && sym p 3 == some "<" && sym p 4 == some ">" &&
  sym p 5 == some "zero?" && sym p 6 == some "negative?" && sym p 7 == some "positive?"

variable {a : Image}

theorem operations (ok : names a.pool) (i : Nat) :
    Arithmetic.Builtins a.pool ((host a).vm i) := by
  simp only [names,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨eq,lt⟩,gt⟩,z⟩,neg⟩,pos⟩ := ok
  constructor
  · intro t x y s
    cases t with
    | zero =>
      change dispatch ((sym a.pool 2).getD "") _ = _
      rw [eq]
      rfl
    | negative =>
      change dispatch ((sym a.pool 3).getD "") _ = _
      rw [lt]
      rfl
    | positive =>
      change dispatch ((sym a.pool 4).getD "") _ = _
      rw [gt]
      rfl
  · intro t x s
    cases t with
    | zero =>
      change dispatch ((sym a.pool 5).getD "") _ = _
      rw [z]
      rfl
    | negative =>
      change dispatch ((sym a.pool 6).getD "") _ = _
      rw [neg]
      rfl
    | positive =>
      change dispatch ((sym a.pool 7).getD "") _ = _
      rw [pos]
      rfl

def Intact (s t : S) := t.locals = s.locals ∧ t.world.outer = s.world.outer

def Preserves (s : S) : Effect → Prop
  | .ok t | .error (.raised _ t) => Intact s t
  | _ => True

theorem marker_preserves (name : String) (v : Bool) (s : S) :
    Preserves s (marker name v s) := by
  unfold marker
  split <;> dsimp only <;> repeat' first | exact And.intro rfl rfl | trivial | split

theorem dispatch_preserves (name : String) (s : S) : Preserves s (dispatch name s) := by
  unfold dispatch
  split
  all_goals
    first
    | exact marker_preserves _ _ _
    | exact And.intro rfl rfl
    | trivial
    | split <;> first | trivial | split <;> first | exact And.intro rfl rfl | trivial

theorem primitive_preserves (p : Site.Pool) (l : Label) (s : S) :
    Preserves s (primitive p l s) := by
  unfold primitive
  split
  all_goals
    repeat' first
      | exact dispatch_preserves _ _
      | exact And.intro rfl rfl
      | trivial
      | split

theorem poll_preserves (kind : String) (s : S) :
    match poll kind s with
    | .ok t | .error t => Intact s t := by
  split <;> rename_i h <;> unfold poll at h <;> dsimp only at h <;> split at h <;>
    cases h <;> exact ⟨rfl,rfl⟩

theorem checkpoint_preserves (kind : String) (s : S) : Preserves s (checkpoint kind s) := by
  unfold checkpoint
  have fact := poll_preserves (phase kind s) s
  cases h : poll (phase kind s) s <;> rw [h] at fact <;> exact fact

theorem unchanged (s : S) (e : Effect) (ok : Preserves s e) (n : Nat) :
    Local.Keeps n s (applyEffect e) := by
  cases e with
  | ok t => exact congrArg (·[n]?) (show Intact s t from ok).1
  | error r => cases r with
    | raised v t => exact congrArg (·[n]?) (show Intact s t from ok).1
    | _ => trivial

theorem private_slot (a : Image) (i n : Nat) : Local.Private a (host a) i n := by
  constructor
  · exact fun l s => unchanged s _ (primitive_preserves a.pool l s) n
  · exact fun s => unchanged s _ (checkpoint_preserves _ s) n
  · intro v s w t op
    have fact := poll_preserves (role a i ++ "-pop") s
    simp only [host] at op
    cases h : poll (role a i ++ "-pop") s <;> rw [h] at fact op
    · cases op
      exact congrArg (·[n]?) (show Intact s _ from fact).1
    · contradiction
  · exact fun _ _ _ _ => rfl

theorem environment (ok : names a.pool) (i : Nat) (ns : List Nat) :
    Formals.Environment a (host a) i ns :=
  ⟨fun _ => rfl,operations ok i,fun n _ => private_slot a i n⟩

private theorem outer (s : S) (e : Effect) (ok : Preserves s e) :
    Frames.Holds (Fields.Same World.outer s) (applyEffect e) := by
  cases e with
  | ok t => exact (show Intact s t from ok).2
  | error r => cases r with
    | raised v t => exact (show Intact s t from ok).2
    | _ => trivial

theorem facts (ok : names a.pool) (calls : Bool) :
    Fields.RuntimeFacts a (runtime a calls) World.outer := by
  have vm : (runtime a calls).vm = (host a).vm := by cases calls <;> rfl
  have pop : (runtime a calls).pop = (host a).pop := by cases calls <;> rfl
  constructor
  · rw [vm]
    exact operations ok
  · intro i n
    have p := private_slot a i n
    cases calls <;> exact ⟨p.primitive,p.interrupt,p.pop,p.restore⟩
  · rw [vm]
    exact fun i l s => outer s _ (primitive_preserves a.pool l s)
  · rw [vm]
    exact fun i s => outer s _ (checkpoint_preserves _ s)
  · intro i v s w t op
    have fact := poll_preserves (role a i ++ "-pop") s
    simp only [pop,host] at op
    cases h : poll (role a i ++ "-pop") s <;> rw [h] at fact op
    · cases op
      exact (show Intact s _ from fact).2
    · contradiction
  · intro i j v s
    cases calls <;> rfl
  · intro i j v s t
    cases calls <;> rfl
  · rw [vm]
    intro i n e s v got
    simp [step,Flow.Machine.advance,host,word,primitive,applyEffect,got]

-- Neither a finite traversal nor an assumption at an individual
-- changed instruction appears in this specialization.
theorem integer_binary {left right : IBF.Input} {m count : Nat} {args : List String}
    (ok : Site.Exec.verify m args left right = .ok (some count)) :
    ∃ a b, Site.read left = .ok (some a) ∧ Site.read right = .ok (some b) ∧
      (names a.pool → ∀ (w : Fields.Layout),
        Captured.check a (plans m args a b) (fun _ _ => true) w →
        ∀ i x y (s : S), (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)) →
        Fields.Valid w World.outer i s →
        Agreement a b (host a) (start i x s) (start i y s)) := by
  obtain ⟨a,b,l,r,proof⟩ := Captured.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro name w checked i x y s ent input
  exact proof (host a) World.outer w checked (facts name false) i x y s (.inr ent) input
    (Fields.opaque_calls (fun _ => rfl))

end FrameCheck
