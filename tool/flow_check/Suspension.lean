import Facts

/-! Facts after a check for interrupts. The ordinary analysis still allows
    an arbitrary handler to replace any part of the state. The additional
    law retains only values on the operand stack on *normal* resumption.
    Local variables, including captured ones, can change. -/
namespace Flow.Facts
open Machine

variable {H : Type} {p : Pool} {rt : Runtime H} {s t : State H} {f : Env}

def Preserved (rt : Runtime H) :=
  ∀ s t, rt.interrupt s = .ok t → t.stack = s.stack

-- One way of supplying the contract. No purity or termination premise
-- on the handler. In particular, it may raise on the second suspension.
def protect (rt : Runtime H) : Runtime H :=
  {rt with interrupt := fun s => (rt.interrupt s).map fun t => {t with stack := s.stack}}

theorem protected_stack (rt : Runtime H) : Preserved (protect rt) := by
  intro s t ok
  cases h : rt.interrupt s with
  | error => simp [protect,h,Except.map] at ok
  | ok => simp [protect,h,Except.map] at ok; cases ok; rfl

def Environment (keep : Bool) (p : Pool) (rt : Runtime H) : Prop :=
  if keep then Allocations p rt ∧ Preserved rt else Allocations p rt

theorem allocated {keep} (h : Environment keep p rt) : Allocations p rt := by
  cases keep
  · exact h
  · exact (show Allocations p rt ∧ Preserved rt from h).1

def resume (f : Env) : Env := {stack := detached f.stack}

theorem Holds.resume_ok (hs : Holds f s) (stable : Preserved rt)
    (ok : rt.interrupt s = .ok t) : Holds (resume f) t := by
  refine ⟨?_, (empty t).2, by simp [resume], (empty t).aliases⟩
  rw [stable s t ok]
  exact Fits.detach hs.1

def Propagate (keep : Bool) (p : Pool) (l : Label) (f : Env) :=
  {post : Nat → Env // ∀ {H : Type} (rt : Runtime H) (s t : State H) (k : Nat),
    Environment keep p rt → Holds f s → (advance p rt l s).2 = .take k t → Holds (post k) t}

private def unchanged (keep : Bool) (p : Pool) (l : Label) (f : Env) :
    Propagate keep p l f :=
  let tr := infer p f l
  ⟨tr.val,fun rt s t k law => tr.property rt s t k (allocated law)⟩

def propagate (p : Pool) (f : Env) : (keep : Bool) → (l : Label) → Propagate keep p l f
  | true, ⟨"jump",_,[]⟩ => ⟨fun _ => resume f,by
    intro H rt s t k law holds go
    change Allocations p rt ∧ Preserved rt at law
    change applyEffect (rt.interrupt s) = .take k t at go
    cases h : rt.interrupt s with
    | error => simp [h,applyEffect] at go
    | ok =>
      simp [h,applyEffect] at go
      obtain ⟨rfl,rfl⟩ := go
      exact holds.resume_ok law.2 h⟩
  | mode,l => unchanged mode p l f

end Flow.Facts
