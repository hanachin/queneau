import FramePlan

/-! Every row validates independently against the original bodies.
    A move consumes actual, non-empty sequences. The next state can
    resume at any checked point, even after a handler or a loop. -/
namespace Site.Exec.Frames
open Flow Flow.Machine Stack

variable {H : Type} {p : Pool} {a b : Body} {r : Links} {xs : List Span}
  {t : Span} {q : Load} {k : Nat} {fromLeft : Bool}

theorem moved_pass (q : Load) (k : Nat) (l : Bool) :
    (moved l q k).toList.all localOp := by
  cases l <;> cases q <;> rfl

theorem moved_pos (q : Load) (k : Nat) (l : Bool) :
    (moved l q k).toList ≠ [] := by
  cases l <;> simp [moved,parallel,sequential]

theorem slots (ok : movedOK p a b t fromLeft q k) :
    (k < a.frame.locals.size ∧ k < b.frame.locals.size) ∧
    q.inBounds p a ∧ q.inBounds p b ∧
    isolated a t.x t.u ∧ isolated b t.y t.v ∧ q.independent k := by
  simp only [movedOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨write,left⟩,right⟩,first⟩,last⟩,sep⟩,_⟩,_⟩ := ok
  exact ⟨write,left,right,first,last,sep⟩

theorem shift_progress (closed : Closed r a b) (exitPC : r t.u t.v)
    (ok : movedOK p a b t fromLeft q k) (view : View H) (rt : Services H) (s : State H) (log : History) :
    Hop p (withParent view rt) a b r localOp t.x t.y s log := by
  simp only [movedOK,Bool.and_eq_true] at ok
  refine straight_progress ok.1.2 ok.2 ⟨moved_pos _ _ _,moved_pos _ _ _⟩ ⟨moved_pass ..,moved_pass ..⟩
    (closed _ _ exitPC) exitPC ?_
  have same := commute p view rt.vm ok.1.1.2 s log
  cases fromLeft
  · exact same.symm
  · exact same

theorem transition (closed : Closed r a b)
    (ok : checkUsing (fetch a) (fetch b) p a b r t) (view : View H) (rt : Services H)
    (s : State H) (log : History) :
    Transit p (withParent view rt) a b r localOp t.x t.y s log := by
  unfold checkUsing at ok
  split at ok
  · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    exact .missing ok.1.2 ok.2
  · split at ok
    · rename_i x y hx hy
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .shared hx hy ok.1.1.2 ok.1.2 ok.2
    · contradiction
  · simp only [Bool.and_eq_true] at ok
    exact .localSteps (Terminal.sound ok.2 (by rfl) s log)
  · simp only [Bool.and_eq_true] at ok
    exact .localSteps (shift_progress closed ok.1 ok.2 view rt s log)

theorem checked (ok : validate p a b xs) :
    FrameMap a b (points xs) ∧
    ∀ {H : Type} (view : View H) (rt : Services H) i j, links (points xs) i j → ∀ s log,
      Transit p (withParent view rt) a b (links (points xs)) localOp i j s log := by
  simp only [validate,Index.relation_eq,Index.lookup_eq,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,_⟩,frame⟩,rows⟩,each⟩ := ok
  obtain ⟨entry,len,options⟩ := inputs (plan := points xs) frame
  have closed := Exec.closed (plan := points xs) rows
  have eq : links (points xs) = link (points xs) := by
    unfold links
    split
    · rename_i h
      simp only [List.isEmpty_iff] at h
      simp [link,h] at entry
    · rfl
  constructor
  · constructor
    · rw [eq]; exact entry
    · rw [eq]; exact ⟨len,options⟩
    · rw [eq]; exact closed
    · exact same_signature frame
  intro H view rt i j atPC s log
  rw [eq] at atPC ⊢
  obtain ⟨pt,mem,rfl,rfl⟩ := link_iff.mp atPC
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp mem
  exact transition closed (List.all_eq_true.mp each row member) view rt s log

end Site.Exec.Frames
