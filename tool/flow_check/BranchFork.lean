import BranchReturn
import JumpSimulation

/-! Splitting on a value that may be true or false. A duplicated
    input to branchif and the old jump have different incoming stacks
    but the very same interrupt operation *after* the pop. The check
    may change state or deliver an exception on both sides. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Jumps
variable {H : Type} {a b : Image} {i p dst : Nat} {host : Host H}
  {mask ma mb : Masks} {due : List Nat} {init : Process H} {rest : List (Saved H)}
  {v : Value} {s : State H} {log : History}

theorem fallUnless (control : ControlsAt a host i) (marked : (mask i).contains p)
    (read : fetch (atIndex a i) p = some ⟨plain "branchunless",p,some dst⟩)
    (yes : v.truth) :
    projected a host mask (here i rest p (put s v) log) = here i rest (p+2) s log := by
  have pass := control (plain "branchunless") (by decide)
  unfold plain at pass
  simp only [projected,omitted,here,marked,relog,Stack.advance,read,plain,pass,if_true,
    tick,service,step,Machine.advance,put,branch,yes,applyEffect,action]
  rfl

theorem fallIf (control : ControlsAt a host i) (marked : (mask i).contains p)
    (read : fetch (atIndex a i) p = some ⟨plain "branchif",p,some dst⟩)
    (no : v.truth = false) :
    projected a host mask (here i rest p (put s v) log) = here i rest (p+2) s log := by
  have pass := control (plain "branchif") (by decide)
  unfold plain at pass
  simp only [projected,omitted,here,marked,relog,Stack.advance,read,plain,pass,if_true,
    tick,service,step,Machine.advance,put,branch,no,applyEffect,action]
  rfl

theorem takeUnless (control : ControlsAt a host i) (quiet : QuietAt a host mask init i due)
    (seen : Jumps.Reaches a host mask init (here i rest p (put s v) log))
    (marked : (mask i).contains p) (solo : due.contains p)
    (read : fetch (atIndex a i) p = some ⟨plain "branchunless",p,some dst⟩)
    (no : v.truth = false) :
    projected a host mask (here i rest p (put s v) log) = here i rest dst s log := by
  have idle : (host.vm i).interrupt s = .ok s :=
    quiet (v := v) (s := put s v) (tail := s.stack) seen solo rfl (by simp [chosen,read,plain,tests,branch,no])
  have pass := control (plain "branchunless") (by decide)
  unfold plain at pass
  simp only [projected,omitted,here,marked,relog,Stack.advance,read,plain,pass,if_true,
    tick,service,step,Machine.advance,put,branch,no,idle,applyEffect,action]
  rfl

theorem togetherPoll {maps : Maps} {l r : List (Saved H)} {j k u w : Nat}
    (ca : ControlsAt a host i) (cb : ControlsAt b host i) (pending : Pending maps l r)
    (left : (ma i).contains j) (right : (mb i).contains k)
    (start : fetch (atIndex a i) j = some ⟨plain "jump",j,some u⟩)
    (other : fetch (atIndex b i) k = some ⟨plain "branchif",k,some w⟩)
    (rows : Rows (links (maps i)) (active (atIndex a i) (j+2)) (active (atIndex b i) (k+2)))
    (next : links (maps i) u w) (yes : v.truth) :
    Together maps (projected a host ma (here i l j (put s v) log))
      (projected b host mb (here i r k (put (put s v) v) log)) := by
  have old := ca (plain "jump") (by decide)
  have useIf := cb (plain "branchif") (by decide)
  unfold plain at old useIf
  simp only [projected,omitted,here,left,right,relog,Stack.advance,start,other,
    plain,old,useIf,if_true,tick,service,step,Machine.advance,put,branch,yes]
  cases h : (host.vm i).interrupt (put s v) with
  | ok t =>
    unfold put at h
    simp [h,applyEffect,action]
    exact ⟨pending,.pc next⟩
  | error out =>
    unfold put at h
    simp [h,applyEffect,action]
    have done := Aligned.finish rows log out
    cases out <;> exact ⟨pending,done⟩

end Site.Exec.Elision
