import DecisionModel
import BranchChoice

/-! Replay one symbolic operation with the real interpreter. The
    scripts supplied by search are data. Each branch, jump, literal
    and operator needs evidence at its precise word PC. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Stack Jumps Elision

def valid (args : List String) (p : Pool) (a : Body) (m d : List Nat) (c : Cell) :=
  decide (fetch a c.pc = some c.op) &&
  match c.action with
  | .test .. => m.contains c.pc
  | .jump dest => Jumps.enabled args && m.contains c.pc && d.contains c.pc &&
      decide (forward a c.pc c.op = some dest)
  | .literal l t =>
    !m.contains c.pc && decide (t ≠ .other ∧ Methods.constant p l = some (t.value .nil))
  | .onNil q => !m.contains c.pc && q.legal args p
  | .predicate u => !m.contains c.pc && (Answer.Source.operator u).allowed args p
  | _ => !m.contains c.pc

variable {H : Type} {a : Image} {i pc : Nat} {host : Host H} {mask : Masks}
  {due : List Nat} {init : Process H} {rest : List (Saved H)}
  {s t : State H} {log : History} {args : List String}

def Cell.taken (c : Cell) (xs : List Token) : Bool :=
  match c.action, xs with
  | .test kind _, t::_ => t.takes kind
  | .jump _, _ => true
  | _, _ => false

def build (s : State H) (w : Value) : List Token → State H
  | [] => s
  | x::xs => put (build s w xs) (x.value w)

private theorem ordinary {l : Label}
    (off : (mask i).contains pc = false)
    (read : fetch (atIndex a i) pc = some ⟨l,pc,none⟩)
    (pass : host.router.allow a.pool i l)
    (eq : scalar a.pool (host.vm i) l (.live s log) = .live t log) :
    projected a host mask (here i rest pc s log) =
      here i rest (nextPC ⟨l,pc,none⟩) t log := by
  rw [visibleStep off read pass]
  simp only [tick,read,service,scalar] at eq ⊢
  cases go : (step a.pool (host.vm i) l s).2 with
  | stop => simp [go] at eq
  | take k u =>
    simp [go] at eq
    obtain ⟨rfl,h⟩ := eq
    simp only [action,h]
    split <;> rfl

-- Tokens keep both Ruby truth and nil-ness. The right operand of a
-- binary comparison must be the actual nil value on the VM stack.
theorem test_value (u : Predicate.Unary) (w : Value) (x : Token) :
    u.test (x.value w) = u.test (x.value .nil) := by
  cases u
  · simp [Predicate.Unary.test,truth]
  all_goals cases x <;> cases w <;> simp [Predicate.Unary.test,Token.value,Value.truth]
  all_goals split <;> simp

private theorem calculate {p : Pool} {vm : Runtime H} {u : Predicate.Unary}
    (law : Pred.Standard p vm u) (w : Value) (x : Token) :
    scalar p vm u.call (.live (Pred.prepare u (put s (x.value w))) log) =
      .live (put s (.bool (u.test (x.value .nil)))) log := by
  have ok : Pred.Rules p vm [u] := by
    intro op h
    rw [List.mem_singleton.mp h]
    exact law
  have eq := Pred.evaluated ok (put s (x.value w)) log
  have code : along p vm u.code (.live (put s (x.value w)) log) =
      scalar p vm u.call (.live (Pred.prepare u (put s (x.value w))) log) := by cases u <;> rfl
  rw [← code,← test_value u w x]
  simpa [Pred.exit,Predicate.apply,put] using eq

theorem predicate_step {p : Pool} {vm : Runtime H} {u : Predicate.Unary}
    {w : Value} {xs ys : List Token} (law : Pred.Standard p vm u) (go : applyTest u xs = some ys) :
    scalar p vm u.call (.live (build s w xs) log) = .live (build s w ys) log := by
  unfold applyTest at go
  cases h : u.binary
  · cases xs with
    | nil => simp [h] at go
    | cons x tail =>
      simp [h] at go
      subst ys
      simpa [Pred.prepare,h,build,Token.value] using
        (calculate (s := build s w tail) (log := log) law w x)
  · cases xs with
    | nil => simp [h] at go
    | cons v xs =>
      cases v <;> try simp [h] at go
      cases xs with
      | nil => contradiction
      | cons x tail =>
        simp at go
        subst ys
        simpa [Pred.prepare,h,build,Token.value,put] using
          (calculate (s := build s w tail) (log := log) law w x)

def QuietJump (a : Image) (host : Host H) (mask : Masks) (init : Process H) (i : Nat) (due : List Nat) :=
  ∀ {pc rest s log}, Jumps.Reaches a host mask init (here i rest pc s log) →
    due.contains pc → ¬ isTest (atIndex a i) pc → (host.vm i).interrupt s = .ok s

structure Frame (a : Image) (host : Host H) (mask : Masks) (init : Process H)
    (i : Nat) (due : List Nat) : Prop where
  controls : ∀ k, ControlsAt a host k
  quiet : QuietAt a host mask init i due
  idle : QuietJump a host mask init i due

def permit (a : Image) (host : Host H) (i : Nat) (c : Cell) :=
  c.action.localOnly (fun l => host.router.allow a.pool i l && Elision.visible l)

def promise (p : Pool) (vm : Runtime H) (c : Cell) :=
  (∀ u, c.action = .predicate u → Pred.Standard p vm u) ∧
  ∀ q, c.action = .onNil q → q.promise p vm

theorem call_nil {q : NilCall} {vm : Runtime H} {p : Pool} {w : Value} {xs ys : List Token}
    (law : q.promise p vm) (go : q.invoke xs = some ys) :
    scalar p vm q.label (.live (build s w xs) log) = .live (build s w ys) log := by
  simp only [NilCall.invoke,guard] at go
  split at go
  case isFalse => contradiction
  simp at go
  rename_i h
  have before : ∀ tail, build s w (q.tokens ++ tail) = q.before (build s w tail) := by
    intro tail
    cases harg : q.arg <;> simp [NilCall.tokens,harg,build,Token.value,NilCall.before,put]
  have after : ∀ tail, build s w (q.output::tail) = q.after (build s w tail) := by
    intro tail
    cases hres : q.result <;> simp [NilCall.output,hres,build,Token.value,NilCall.after,put]
  subst ys
  rw [after]
  exact (congrArg (fun stk => scalar p vm q.label (.live (build s w stk) log)) h).trans
    (by rw [before]; exact NilCall.action law _ _)

-- All three MRI tests pop exactly once. An interrupt check occurs
-- only on the taken edge, after the pop. This uses the same dynamic
-- obligation as every other projected decision in the table.
theorem checked_branch {kind : Predicate.Jump} {v : Value} {dst : Nat}
    (control : ControlsAt a host i) (quiet : QuietAt a host mask init i due)
    (seen : Jumps.Reaches a host mask init (here i rest pc (put s v) log))
    (marked : (mask i).contains pc) (solo : branch kind.name v → due.contains pc)
    (read : fetch (atIndex a i) pc = some ⟨plain kind.name,pc,some dst⟩) :
    projected a host mask (here i rest pc (put s v) log) =
      here i rest (if branch kind.name v then dst else pc+2) s log := by
  have pass := control (plain kind.name) (by cases kind <;> decide)
  have idle : branch kind.name v → (host.vm i).interrupt s = .ok s := by
    intro yes
    have test : tests (plain kind.name) := by cases kind <;> decide
    exact quiet (v := v) (s := put s v) (tail := s.stack) seen (solo yes) rfl
      (by simp [chosen,read,test,show (plain kind.name).opcode = kind.name from rfl,yes])
  cases h : branch kind.name v with
  | false =>
    cases kind <;> simp only [Predicate.Jump.name,plain] at pass h read ⊢ <;>
      simp only [projected,omitted,here,marked,relog,Stack.advance,read,pass,if_true,
        tick,service,step,Machine.advance,put,h,Bool.false_eq_true,if_false,action] <;> rfl
  | true =>
    have poll := idle h
    cases kind <;> simp only [Predicate.Jump.name,plain] at pass h read ⊢ <;>
      simp only [projected,omitted,here,marked,relog,Stack.advance,read,pass,if_true,
        tick,service,step,Machine.advance,put,h,poll,applyEffect,action] <;> rfl

theorem perform {c : Cell} {xs : List Token} {out : Spot} {w : Value}
    (frame : Frame a host mask init i due)
    (seen : Jumps.Reaches a host mask init (here i rest c.pc (build s w xs) log))
    (ok : valid args a.pool (atIndex a i) (mask i) due c)
    (required : c.taken xs → due.contains c.pc)
    (pass : permit a host i c) (law : promise a.pool (host.vm i) c)
    (next : c.move xs = some out) :
    projected a host mask (here i rest c.pc (build s w xs) log) =
      here i rest out.pc (build s w out.stack) log := by
  obtain ⟨p,act⟩ := c
  have control := frame.controls i
  have quiet : QuietAt a host mask init i due := frame.quiet
  cases act <;> simp only [valid,Cell.move,Cell.op,Action.label,Action.dest,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',permit,Action.localOnly] at ok next pass
  case dup =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases next
      exact Elision.dup (s := put (build s w tail) (x.value w))
        (v := x.value w) (tail := (build s w tail).stack) control ok.2 ok.1 rfl
  case pop =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases next
      exact Elision.pop (s := put (build s w tail) (x.value w))
        (v := x.value w) (tail := (build s w tail).stack) control ok.2 ok.1 rfl
  case predicate u =>
    obtain ⟨stk,go,rfl⟩ := Option.map_eq_some_iff.mp next
    exact ordinary ok.2.1 ok.1 pass.1 (predicate_step (law.1 u rfl) go)
  case onNil q =>
    obtain ⟨stk,go,rfl⟩ := Option.map_eq_some_iff.mp next
    exact ordinary ok.2.1 ok.1 pass.1 (call_nil (law.2 q rfl) go)
  case literal l token =>
    cases next
    have value : Methods.constant a.pool l = some (token.value w) := by
      cases token <;> first | exact ok.2.2.2 | exact False.elim (ok.2.2.1 rfl)
    exact ordinary ok.2.1 ok.1 pass.1 (Replay.inert value)
  case test kind dst =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases next
      obtain ⟨read,marked⟩ := ok
      have solo : branch kind.name (x.value w) → due.contains p := by
        rw [test_semantics]
        exact required
      have step := checked_branch (s := build s w tail) (kind := kind) (v := x.value w)
        control quiet seen marked solo read
      rw [test_semantics] at step
      exact step
  case jump dest =>
    cases next
    obtain ⟨read,⟨⟨_,marked⟩,solo⟩,jump⟩ := ok
    have no : ¬ isTest (atIndex a i) p := by simp [isTest,read,tests,plain]
    have ca : Controls a host := fun k label valid =>
      frame.controls k label (Bool.or_eq_true_iff.mpr (.inl valid))
    exact (Jumps.skip ca marked read jump (frame.idle seen solo no) rest log).1

end Site.Exec.Decision
