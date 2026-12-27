import DecisionWalk

/-! A branch can be shared by the nil and non-nil paths of optional
    dispatch. After popping the test value the states must be equal.
    Pair the interrupt operations themselves. Their results are fully
    arbitrary and may raise into the enclosing rescue or ensure. -/
namespace Site.Exec.Decision.Joint
open Flow Flow.Machine Stack Jumps Elision

def guardAt (a b : Body) (ma mb : List Nat) (r : Links) (q : Joint) :=
  ma.contains q.x && mb.contains q.y && r (q.x+2) (q.y+2) &&
  rowCheck r (active a (q.x+2)) (active b (q.y+2)) &&
  (Pred.target a q.x q.kind).any fun u =>
    (Pred.target b q.y q.kind).any fun v => r u v

def compatible (kind : Predicate.Jump) : List Token → List Token → Bool
  | x::xs,y::ys => x.takes kind == y.takes kind && xs == ys
  | _,_ => false

def parallel (a b : Body) (ma mb : List Nat) (r : Links) (x y : Nat) :=
  ma.contains x && mb.contains y &&
    [Predicate.Jump.ifTrue,.ifFalse,.ifNil].any fun kind => guardAt a b ma mb r ⟨kind,x,y⟩

variable {H : Type} {a b : Image} {i : Nat} {host : Host H}
  {ma mb mask : Masks} {maps : Maps} {rest l r : List (Saved H)}
  {s : State H} {log : History} {q : Joint} {pc dst : Nat} {kind : Predicate.Jump}

-- Only the pre-pop observation can differ. No silent-poll premise.
private def transfer (a : Image) (host : Host H) (i : Nat) (r : List (Saved H))
    (pc dst : Nat) (s : State H) (log : History) (taken : Bool) : Process H :=
  if taken then
    match (host.vm i).interrupt s with
    | .ok t => here i r dst t log
    | .error out => ⟨i,r,finish (active (atIndex a i) (pc+2)) log out⟩
  else here i r (pc+2) s log

private theorem run {v : Value} (ca : ControlsAt a host i)
    (mark : (mask i).contains pc) (op : Pred.target (atIndex a i) pc kind = some dst) :
    projected a host mask (here i rest pc (put s v) log) =
      transfer a host i rest pc dst s log (branch kind.name v) := by
  have read := Pred.located op
  have pass := ca (plain kind.name) (by cases kind <;> decide)
  have act : Machine.advance a.pool (host.vm i) (plain kind.name) (put s v) =
      (if branch kind.name v then (true,applyEffect ((host.vm i).interrupt s))
       else (false,Action.take 1 s)) := by cases kind <;> rfl
  simp only [projected,omitted,here,mark,relog,Stack.advance,read,Pred.branchOp,pass,
    if_true,tick,service,step,act,transfer]
  cases e : branch kind.name v with
  | false => rfl
  | true =>
    cases h : (host.vm i).interrupt s with
    | ok => simp [applyEffect,action]
    | error out => cases out <;> simp [applyEffect,action,finish] <;> rfl

theorem take {x y : Value}
    (ca : ControlsAt a host i) (cb : ControlsAt b host i) (pending : Pending maps l r)
    (ok : guardAt (atIndex a i) (atIndex b i) (ma i) (mb i) (links (maps i)) q)
    (align : branch q.kind.name x = branch q.kind.name y) :
    Together maps (projected a host ma (here i l q.x (put s x) log))
      (projected b host mb (here i r q.y (put s y) log)) := by
  simp only [guardAt,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨left,right⟩,fall⟩,rows⟩,u,old,v,new,jump⟩ := ok
  rw [run ca left old,run cb right new,align]
  unfold transfer
  split
  · cases e : (host.vm i).interrupt s with
    | ok => exact ⟨pending,.pc jump⟩
    | error out => exact ⟨pending,Aligned.finish (rows_ok rows) log out⟩
  · exact ⟨pending,.pc fall⟩

private theorem consumes_test {b : Body} {pc : Nat} (valid : (Pred.target b pc kind).isSome) :
    consumes b pc := by
  obtain ⟨dst,h⟩ := Option.isSome_iff_exists.mp valid
  have read := Pred.located h
  cases kind <;> simp [consumes,read,Pred.branchOp,Predicate.Jump.name]

-- The ordinary path that really invoked the send may reach the
-- same two tests with *equal* values or with an empty VM stack.
theorem shared {x y : Nat}
    (ca : ControlsAt a host i) (cb : ControlsAt b host i) (pending : Pending maps l r)
    (ok : parallel (atIndex a i) (atIndex b i) (ma i) (mb i) (links (maps i)) x y) :
    Next a b host maps ma mb (here i l x s log) (here i r y s log) := by
  refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
  obtain ⟨kind,_,joint⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨stack,locals,receiver,world⟩ := s
  rw [walk,walk,walk,walk]
  cases stack with
  | nil =>
    simp only [guardAt,Bool.and_eq_true,Option.any_eq_true] at joint
    obtain ⟨_,u,old,v,new,_⟩ := joint
    rw [underflow ca (consumes_test (Option.isSome_iff_exists.mpr ⟨u,old⟩)) rfl,
        underflow cb (consumes_test (Option.isSome_iff_exists.mpr ⟨v,new⟩)) rfl]
    exact ⟨pending,.done⟩
  | cons val tail =>
    exact take (s := ⟨tail,locals,receiver,world⟩) (x := val) (y := val) ca cb pending joint rfl

end Site.Exec.Decision.Joint
