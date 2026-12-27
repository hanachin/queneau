import TraceAgreement

/-! Taken conditional branches are real MRI interrupt points.
    The host promise applies to the exact post-pop state at a marked
    branch that is reached and taken. The trace records the pre-pop
    stack. Neither value-producing calls nor their effects are hidden. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Jumps
variable {H : Type} {a : Image} {i p dst : Nat} {host : Host H}
  {mask : Masks} {due : List Nat} {init : Process H} {rest : List (Saved H)}
  {v : Value} {tail : List Value} {s : State H} {log : History}

def here (i : Nat) (rest : List (Saved H)) (p : Nat) (s : State H) (log : History) : Process H :=
  ⟨i,rest,⟨.pc p s,log⟩⟩

def tests (l : Label) := decide (l = plain "branchif" ∨ l = plain "branchunless")

def isTest (a : Body) (pc : Nat) :=
  (fetch a pc).any fun op =>
    tests op.label && op.dest.any fun target => pc+2 < target && target < a.size

def chosen (a : Body) (pc : Nat) (v : Value) :=
  (fetch a pc).any fun op =>
    if op.label.opcode == "branchunless" then !v.truth
    else op.label.opcode == "branchif" && v.truth

def visible (l : Label) := !tests l && l.opcode != "jump"

-- No assumption about incoming calls, non-taken tests, leave, or
-- interrupts in a producer. Only the particular marked PCs qualify.
def QuietAt (a : Image) (host : Host H) (mask : Masks) (init : Process H) (i : Nat) (due : List Nat) :=
  ∀ {pc rest s log} {v : Value} {tail : List Value},
    Jumps.Reaches a host mask init (here i rest pc s log) →
    due.contains pc → s.stack = v :: tail → chosen (atIndex a i) pc v →
      (host.vm i).interrupt {s with stack := tail} = .ok {s with stack := tail}

def ControlsAt (a : Image) (host : Host H) (i : Nat) :=
  ∀ l, (terminal l || ["dup","pop","branchif","branchunless"].contains l.opcode) → host.router.allow a.pool i l

theorem visibleStep {op : Op}
    (off : (mask i).contains p = false)
    (read : fetch (atIndex a i) p = some op)
    (pass : host.router.allow a.pool i op.label) :
    projected a host mask (here i rest p s log) =
      ⟨i,rest,tick a.pool (service host i) (atIndex a i) ⟨.pc p s,log⟩⟩ := by
  simp only [projected,omitted,here,off,reduceCtorEq,if_false,Stack.advance,read,pass,if_true]

theorem dup (control : ControlsAt a host i)
    (off : (mask i).contains p = false)
    (read : fetch (atIndex a i) p = some ⟨plain "dup",p,none⟩)
    (stack : s.stack = v :: tail) :
    projected a host mask (here i rest p s log) =
      here i rest (p+1) {s with stack := v :: s.stack} log := by
  rw [visibleStep off read (control (plain "dup") (by decide))]
  simp only [tick,read,service,step,Machine.advance,plain,stack,action]
  rfl

theorem pop (control : ControlsAt a host i)
    (off : (mask i).contains p = false)
    (read : fetch (atIndex a i) p = some ⟨plain "pop",p,none⟩)
    (stack : s.stack = v :: tail) :
    projected a host mask (here i rest p s log) =
      here i rest (p+1) {s with stack := tail} log := by
  rw [visibleStep off read (control (plain "pop") (by decide))]
  simp only [tick,read,service,step,Machine.advance,plain,stack,action]
  rfl

theorem taken (control : ControlsAt a host i) (quiet : QuietAt a host mask init i due)
    (seen : Jumps.Reaches a host mask init (here i rest p s log))
    (marked : (mask i).contains p) (solo : due.contains p)
    (read : fetch (atIndex a i) p = some ⟨plain "branchif",p,some dst⟩)
    (stack : s.stack = v :: tail) (yes : v.truth) :
    projected a host mask (here i rest p s log) = here i rest dst {s with stack := tail} log ∧
      emitted a host (here i rest p s log) = [.poll (v :: tail)] := by
  have idle := quiet seen solo stack (by simp [chosen,read,plain,yes])
  have pass := control (plain "branchif") (by decide)
  unfold plain at pass
  simp only [projected,omitted,here,marked,emitted,relog,Stack.advance,read,plain,pass,if_true,
    tick,service,step,Machine.advance,stack,branch,yes,idle,applyEffect,action]
  exact ⟨rfl,rfl⟩

-- This is the only assumption used to derive the direction of
-- a test of a call result. Non-nil still allows false.
theorem truth {v : Value} (ok : Contracts.Return.truthy.info.ok v) : v.truth := by
  have nn : v ≠ .nil := ok.1 rfl
  have nf : v ≠ .bool false := ok.2 rfl
  cases v <;> simp_all [Value.truth]

-- Results either stay on the stack (dup + branchif against no
-- further operation) or are discarded (branchif against pop).
def markedTest (b : Body) (mark due : List Nat) (p dst : Nat) :=
  (mark.contains p && due.contains p) && p+2 < dst && dst < b.size &&
    decide (fetch b p = some ⟨plain "branchif",p,some dst⟩)

def arm (b : Body) (mark due : List Nat) (p dst : Nat) (test keep : Bool) :=
  if test then
    if keep then
      !mark.contains p && decide (fetch b p = some ⟨plain "dup",p,none⟩) &&
        markedTest b mark due (p+1) dst
    else markedTest b mark due p dst
  else if keep then p == dst
  else !mark.contains p && decide (fetch b p = some ⟨plain "pop",p,none⟩) && p+1 == dst

theorem runArm {test keep : Bool}
    (control : ControlsAt a host i) (quiet : QuietAt a host mask init i due)
    (seen : Jumps.Reaches a host mask init (here i rest p s log))
    (code : arm (atIndex a i) (mask i) due p dst test keep)
    (stack : s.stack = v :: tail) (yes : v.truth) :
    ∃ n, walk (projected a host mask) n (here i rest p s log) =
      here i rest dst (if keep then s else {s with stack := tail}) log := by
  cases test <;> cases keep <;>
    simp only [arm, Bool.false_eq_true, if_false, if_true, markedTest, Bool.and_eq_true,
      Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at code ⊢
  · rw [← code.2]
    exact ⟨1,pop control code.1.1 code.1.2 stack⟩
  · exact ⟨0,by rw [code]; rfl⟩
  · exact ⟨1,(taken control quiet seen code.1.1.1.1 code.1.1.1.2 code.2 stack yes).1⟩
  · have h := dup (rest := rest) (log := log) control code.1.1 code.1.2 stack
    have t := taken control quiet (seen.after h) code.2.1.1.1.1 code.2.1.1.1.2 code.2.2 rfl yes
    refine ⟨2,?_⟩
    rw [walk,h]
    exact t.1

end Site.Exec.Elision
