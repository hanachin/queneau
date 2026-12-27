import HoistStep
import DecisionSite

/-! Execute one side of the certified interval in the projected
    machine. The same lemmas apply when the earlier read is on the
    old side and when it is on the new side. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack Jumps Elision Hidden

def Read.tail (left : Bool) (w : List Value) (base : List Value) (q : Read) :=
  if left == q.earlyLeft then w ++ base else base

variable {H : Type} {a : Image} {f x y : Nat} {host : Host H} {ma : Masks}
  {s : State H} {log : History} {l : List (Saved H)}
  {q : Read} {p : Pool} {w : List Value} {base : List Value}

abbrev Permit (host : Host H) (p : Pool) (f : Nat) (op : Label) :=
  host.router.allow p f op && Elision.visible op

theorem run {ls : List Label} (same : p = a.pool) (ha : Choice.LocalPath a host ma f l)
    (code : straight (atIndex a f) (active (atIndex a f) y) y x ls)
    (pass : ls.all (Permit host p f)) (s : State H) (log : History) :
    ∃ n, (ls ≠ [] → 0 < n) ∧
      walk (projected a host ma) n (here f l x s log) =
      Process.mk f l (resume (active (atIndex a f) y) y (along p (host.vm f) ls (.live s log))) := by
  subst p
  obtain ⟨n,nz,proof⟩ := following a.pool (service host f) code pass s log
  exact ⟨n,nz,proof.embed ha⟩

theorem enter {left : Bool} (same : p = a.pool) (ha : Choice.LocalPath a host ma f l)
    (code : straight (atIndex a f) (active (atIndex a f) y) y x (q.before left))
    (pass : (q.key.code q.event).all (Permit host p f))
    (holds : q.key.Has p (host.vm f) s w) (empty : s.stack = []) :
    ∃ n, walk (projected a host ma) n (here f l x (save s base) log) =
        here f l y (save s (q.tail left w base)) log := by
  unfold Read.before at code
  unfold Read.tail
  by_cases side : left == q.earlyLeft
  · simp only [side,if_true] at code ⊢
    obtain ⟨n,_,go⟩ := run same ha code pass (save s base) log
    have initial : q.key.Has p (host.vm f) (save s base) w := holds.stack _
    rw [initial.read] at go
    exact ⟨n,by simpa [save,empty,here,resume,put] using go⟩
  · simp [side,straight] at code
    subst y
    exact ⟨0,by simp [side,walk]⟩

theorem exitPath {left : Bool} (same : p = a.pool) (ha : Choice.LocalPath a host ma f l)
    (code : straight (atIndex a f) (active (atIndex a f) y) y x (q.after left))
    (pass : (q.key.code 0).all (Permit host p f))
    (holds : q.key.Has p (host.vm f) s w) (empty : s.stack = []) :
    ∃ n, walk (projected a host ma) n (here f l x (save s (q.tail left w base)) log) =
        here f l y (save s (w ++ base)) log := by
  unfold Read.after at code
  unfold Read.tail
  by_cases side : left == q.earlyLeft
  · simp [side,straight] at code
    subst y
    exact ⟨0,by simp [side,walk]⟩
  · simp only [if_neg side] at code ⊢
    obtain ⟨n,_,go⟩ := run same ha code pass (save s base) log
    have initial : q.key.Has p (host.vm f) (save s base) w := holds.stack _
    rw [initial.read] at go
    exact ⟨n,by simpa [save,empty,here,resume,put] using go⟩

-- The branch itself is shared. The poll can terminate execution or
-- change the world. Its post-pop operands below the temporary stack
-- are private to this frame and unavailable to interrupt handlers.
theorem choose {source : Source} {kind : Predicate.Jump} {fall taken : Nat} {v : Value} {vs : List Value}
    (control : ControlsAt a host f) (polls : Checkpoints p (host.vm f) source)
    (code : branchAt (atIndex a f) (ma f) x kind fall taken)
    (stack : s.stack = v :: vs) :
    projected a host ma (here f l x (save s base) log) =
      if branch kind.name v then
        match (host.vm f).interrupt {s with stack := vs} with
        | .ok t => here f l taken (save t base) log
        | .error e => ⟨f,l,finish (active (atIndex a f) fall) log e⟩
      else here f l fall (save {s with stack := vs} base) log := by
  simp only [branchAt,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨⟨actual,rfl⟩,mark⟩ := code
  have popped : save s base = put (save {s with stack := vs} base) v := by
    simp [save,put,stack]
  rw [popped,Decision.Joint.run control mark actual]
  unfold Decision.Joint.transfer
  rw [polls.frame]
  cases (host.vm f).interrupt {s with stack := vs} <;> rfl

end Site.Exec.Hoist
