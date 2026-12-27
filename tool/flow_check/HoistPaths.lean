import HoistStep
import DecisionSite

/-! Execute one side of the certified interval in the projected
    machine. The same lemmas apply when the earlier read is on the
    old side and when it is on the new side. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack Jumps Elision Hidden

def Read.tail (left : Bool) (w : Value) (base : List Value) (q : Read) :=
  if left == q.earlyLeft then w :: base else base

variable {H : Type} {a : Image} {f x y : Nat} {host : Host H} {ma : Masks}
  {s : State H} {log : History} {init : Process H} {da : List Nat} {l : List (Saved H)}
  {q : Read} {p : Pool} {w : Value} {base : List Value}

abbrev Permit (host : Host H) (p : Pool) (f : Nat) (op : Label) :=
  host.router.allow p f op && Elision.visible op

theorem onward {u v : Process H} {n : Nat}
    (seen : Jumps.Reaches a host ma init u) (go : walk (projected a host ma) n u = v) :
    Jumps.Reaches a host ma init v := by
  obtain ⟨k,h⟩ := seen
  exact ⟨k+n,by rw [walk_add,h]; exact go⟩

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
        here f l y (save s (w :: base)) log := by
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

theorem choose {kind : Predicate.Jump} {fall taken : Nat} {v : Value} {vs : List Value}
    (fa : Decision.Frame a host ma init f da)
    (before : Jumps.Reaches a host ma init (here f l x (save s base) log))
    (code : branchAt (atIndex a f) (ma f) da x kind fall taken)
    (stack : s.stack = v :: vs) :
    projected a host ma (here f l x (save s base) log) =
      here f l (if branch kind.name v then taken else fall)
        (save {s with stack := vs} base) log := by
  simp only [branchAt,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨⟨⟨actual,rfl⟩,mark⟩,due⟩ := code
  have popped : save s base = put (save {s with stack := vs} base) v := by
    simp [save,put,stack]
  rw [popped] at before ⊢
  exact Decision.checked_branch (fa.controls f) fa.quiet before mark (fun _ => due) actual

end Site.Exec.Hoist
