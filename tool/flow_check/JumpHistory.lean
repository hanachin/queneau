import JumpRows

/-! Project the trace of an actual execution, never its control or
    exception state. The explicit premise concerns only visits made
    to the extra jump PCs. Retained polls still use the full runtime. -/
namespace Site.Exec.Jumps
open Flow Flow.Machine Stack
variable {H : Type} {b : Image} {host : Host H}

abbrev Masks := Nat → List Nat

def omitted (mask : Masks) (x : Process H) :=
  match x.top.place with
  | .pc pc _ => (mask x.index).contains pc
  | _ => false

def relog (x : Process H) (log : History) : Process H :=
  {x with top := {x.top with history := log}}

def projected (b : Image) (host : Host H) (mask : Masks) (x : Process H) :=
  let y := Stack.advance b host x
  if omitted mask x then relog y x.top.history else y

-- Only histories are projected. The underlying execution still runs
-- the interrupt operation with the full state at every marked PC.
def Idle (b : Image) (host : Host H) (mask : Masks) (initial : Process H) :=
  ∀ n i rest pc s log, Stack.run b host n initial = ⟨i,rest,⟨.pc pc s,log⟩⟩ →
    (mask i).contains pc → (host.vm i).interrupt s = .ok s

def Controls (b : Image) (host : Host H) :=
  ∀ i l, terminal l → host.router.allow b.pool i l

theorem more {mask : Masks} (x : Process H) :
    x.top.history <:+ (projected b host mask x).top.history := by
  unfold projected
  split
  · exact List.suffix_rfl
  · exact Stack.more x

private theorem commute (x : Process H) (past : History) :
    Stack.advance b host (relog x (x.top.history ++ past)) =
      relog (Stack.advance b host x) ((Stack.advance b host x).top.history ++ past) := by
  obtain ⟨i,rest,⟨place,log⟩⟩ := x
  cases place with
  | pc pc s =>
    simp only [Stack.advance,relog,tick,invoke,action,finish,record]
    repeat' first | rfl | split
  | done out =>
    cases rest <;> cases out <;> simp only [Stack.advance,relog,back]
    repeat' first | rfl | split
  | trap rows v s =>
    simp only [Stack.advance,relog,enter,handle,finish]
    repeat' first | rfl | split

-- At most one mark is emitted in one step. Compute the contribution
-- to the trace by taking that step with an empty history.
def emitted (b : Image) (host : Host H) (x : Process H) :=
  (Stack.advance b host (relog x [])).top.history

theorem full (b : Image) (host : Host H) (x : Process H) :
    (Stack.advance b host x).top.history = emitted b host x ++ x.top.history := by
  exact congrArg (fun p => p.top.history) (commute (b := b) (host := host)
    (relog x []) x.top.history)

theorem contribution (b : Image) (host : Host H) (x : Process H) (log : History) :
    Stack.advance b host (relog x log) =
      relog (Stack.advance b host x) (emitted b host x ++ log) := by
  have step : Stack.advance b host x =
      relog (Stack.advance b host (relog x [])) (emitted b host x ++ x.top.history) :=
    commute (relog x []) x.top.history
  rw [step]
  exact commute (relog x []) log

def visible (b : Image) (host : Host H) (mask : Masks) (x : Process H) : Nat → History
  | 0 => x.top.history
  | n+1 =>
    let old := Stack.run b host n x
    (if omitted mask old then [] else emitted b host old) ++ visible b host mask x n

theorem actual (b : Image) (host : Host H) (mask : Masks) (x : Process H) (n : Nat) :
    walk (projected b host mask) n x =
      relog (Stack.run b host n x) (visible b host mask x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk_add,ih]
    rw [visible]
    unfold Stack.run
    rw [walk_add]
    have ignore (y : Process H) (h : History) : omitted mask (relog y h) = omitted mask y := rfl
    simp only [walk,projected,contribution,ignore]
    split <;> rfl

theorem visited {mask : Masks} {x : Process H} (idle : Idle b host mask x)
    {i pc : Nat} {rest : List (Saved H)} {s : State H} {log : History}
    (reach : ∃ k, walk (projected b host mask) k x = ⟨i,rest,⟨.pc pc s,log⟩⟩)
    (yes : (mask i).contains pc) : (host.vm i).interrupt s = .ok s := by
  obtain ⟨k,reach⟩ := reach
  rw [actual] at reach
  generalize eq : Stack.run b host k x = orig at reach
  obtain ⟨j,r,⟨place,history⟩⟩ := orig
  cases reach
  exact idle k j r pc s history eq yes


theorem skip {mask : Masks} {i pc dst : Nat} {op : Op}
    (localJump : Controls b host) (yes : (mask i).contains pc)
    (found : fetch (atIndex b i) pc = some op) (jump : forward (atIndex b i) pc op = some dst)
    {s : State H} (idle : (host.vm i).interrupt s = .ok s)
    (rest : List (Saved H)) (log : History) :
    projected b host mask ⟨i,rest,⟨.pc pc s,log⟩⟩ = ⟨i,rest,⟨.pc dst s,log⟩⟩ ∧
      emitted b host ⟨i,rest,⟨.pc pc s,log⟩⟩ = [.poll s.stack] := by
  obtain ⟨_,label,dest,_⟩ := forward_ok jump
  have pass := localJump i (plain "jump") (by decide)
  unfold plain at pass
  simp only [projected,emitted,relog,omitted,yes,Stack.advance,found,label,pass,if_true,
    tick,service,step,Machine.advance,plain,idle,applyEffect,action,dest]
  exact ⟨rfl,rfl⟩

def Observes (b : Image) (host : Host H) (mask : Masks) (x : Process H) (events : List Mark) :=
  ∃ k, events.reverse <:+ visible b host mask x k

def Returns (b : Image) (host : Host H) (mask : Masks) (x : Process H) (i : Nat)
    (v : Result H) (log : History) :=
  ∃ n real, Stack.run b host n x = ⟨i,[],⟨.done v,real⟩⟩ ∧ visible b host mask x n = log

theorem stops {mask : Masks} {x : Process H} {i : Nat} {v : Result H} {log : History} :
    Returns b host mask x i v log ↔
      ∃ n, walk (projected b host mask) n x = ⟨i,[],⟨.done v,log⟩⟩ := by
  constructor
  · rintro ⟨n,real,hit,rfl⟩
    exact ⟨n,by rw [actual,hit]; rfl⟩
  · rintro ⟨n,hit⟩
    rw [actual] at hit
    generalize eq : Stack.run b host n x = orig at hit
    obtain ⟨j,r,⟨place,history⟩⟩ := orig
    cases hit
    exact ⟨n,history,eq,rfl⟩

theorem result {mask : Masks} {x : Process H} {i : Nat} {v : Result H} :
    (∃ log, Returns b host mask x i v log) ↔ ∃ log, Stack.Returns b host x i v log := by
  constructor
  · rintro ⟨_,n,real,hit,_⟩
    exact ⟨real,n,hit⟩
  · rintro ⟨real,n,hit⟩
    exact ⟨_,n,real,hit,rfl⟩

-- Silence is observable separately from agreement of visible histories.
-- The prefix after projection is a sublist of the real prefix. Only
-- the one poll identified by 'skip' can be dropped on checked runs.
theorem subset (b : Image) (host : Host H) (mask : Masks) (x : Process H) (n : Nat) :
    List.Sublist (visible b host mask x n) (Stack.run b host n x).top.history := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [visible]
    unfold Stack.run
    rw [walk_add]
    change List.Sublist _ (Stack.advance b host (Stack.run b host n x)).top.history
    rw [full]
    apply List.Sublist.append _ ih
    split
    · exact List.nil_sublist _
    · exact List.Sublist.refl _

end Site.Exec.Jumps
