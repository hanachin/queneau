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
  | .test .. => m.contains c.pc && d.contains c.pc
  | .jump dest => Jumps.enabled args && m.contains c.pc && d.contains c.pc &&
      decide (forward a c.pc c.op = some dest)
  | .literal l t =>
    !m.contains c.pc && decide (t ≠ .other ∧ Methods.constant p l = some (t.value .nil))
  | .negate => !m.contains c.pc && (Answer.Source.operator .negate).allowed args p
  | _ => !m.contains c.pc

variable {H : Type} {a : Image} {i pc : Nat} {host : Host H} {mask : Masks}
  {due : List Nat} {init : Process H} {rest : List (Saved H)}
  {s t : State H} {log : History} {args : List String}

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

theorem opposite (law : Pred.Standard a.pool (host.vm i) .negate)
    (w : Value) (x : Token) :
    scalar a.pool (host.vm i) Predicate.Unary.negate.call (.live (put s (x.value w)) log) =
      .live (put s (.bool (!x.truth))) log := by
  have ok : Pred.Rules a.pool (host.vm i) [.negate] := by
    intro op h
    rw [List.mem_singleton.mp h]
    exact law
  have eq := Pred.evaluated ok (put s (x.value w)) log
  simpa [Pred.exit,Predicate.apply,Predicate.Unary.code,Predicate.Unary.binary,
    Predicate.Unary.test,put,truth,along] using eq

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
  c.action = .negate → Pred.Standard p vm .negate

theorem perform {c : Cell} {xs : List Token} {out : Spot} {w : Value}
    (frame : Frame a host mask init i due)
    (seen : Jumps.Reaches a host mask init (here i rest c.pc (build s w xs) log))
    (ok : valid args a.pool (atIndex a i) (mask i) due c)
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
  case negate =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases next
      exact ordinary ok.2.1 ok.1 pass.1 (opposite (law rfl) w x)
  case literal l token =>
    cases next
    have value : Methods.constant a.pool l = some (token.value w) := by
      cases token <;> first | exact ok.2.2.2 | exact False.elim (ok.2.2.1 rfl)
    exact ordinary ok.2.1 ok.1 pass.1 (Replay.inert value)
  case test pos dst =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases next
      obtain ⟨read,marked,solo⟩ := ok
      let base := build s w tail
      cases pos <;> cases h : x.truth <;> simp only [Bool.false_eq_true,if_false,if_true,
        beq_self_eq_true] at read ⊢
      · exact takeUnless control quiet seen marked solo read ((truth w x).trans h)
      · exact fallUnless control marked read ((truth w x).trans h)
      · exact fallIf control marked read ((truth w x).trans h)
      · exact (taken (v := x.value w) (tail := base.stack) control quiet seen marked solo read rfl
          ((truth w x).trans h)).1
  case jump dest =>
    cases next
    obtain ⟨read,⟨⟨_,marked⟩,solo⟩,jump⟩ := ok
    have no : ¬ isTest (atIndex a i) p := by simp [isTest,read,tests,plain]
    have ca : Controls a host := fun k label valid =>
      frame.controls k label (Bool.or_eq_true_iff.mpr (.inl valid))
    exact (Jumps.skip ca marked read jump (frame.idle seen solo no) rest log).1

end Site.Exec.Decision
