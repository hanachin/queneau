import BodyHidden
import BodyLocals

/-! Moving an inert literal past an expression may transfer a source
    event to its first word. Strip the two private stack tails, execute
    the common operand, and put the tails back only on normal return. -/
namespace Site.Exec.Stack.Moved
open Flow Flow.Machine Operands

variable {H : Type} {p : Pool} {vm : Runtime H} {xs : Array Label} {l : Label}

def clear (xs : Array Label) := xs.modify 0 fun op => {op with event := 0}

structure Allowed (p : Pool) (vm : Runtime H) (xs : Array Label) : Prop where
  privateStack : ∀ op ∈ xs.toList, Hidden.Independent p vm op
  metadata : ∀ op rest, xs.toList = op :: rest → ∀ s,
    vm.primitive p {op with event := 0} s = vm.primitive p op s

private theorem quiet {s : State H} {log : History}
    (ok : vm.primitive p {l with event := 0} s = vm.primitive p l s) :
    scalar p vm {l with event := 0} (.live s log) = scalar p vm l (.live s log) := by
  have same : Flow.Machine.advance p vm {l with event := 0} s = Flow.Machine.advance p vm l s := by
    obtain ⟨name,event,args⟩ := l
    simp only [Flow.Machine.advance]
    split <;> first | rfl | rw [ok]
  simp [scalar,step,same,record]

theorem strip (ok : Allowed p vm xs) (s : State H) (log : History) :
    Site.run (scalar p vm) (clear xs) (.live s log) =
      Site.run (scalar p vm) xs (.live s log) := by
  unfold Site.run clear
  rw [← Array.foldl_toList, ← Array.foldl_toList,Array.toList_modify]
  cases h : xs.toList with
  | nil => rfl
  | cons a more =>
    simp only [List.modify_zero_cons,List.foldl_cons]
    rw [quiet (ok.metadata _ _ h s)]

def empty (s : State H) := {s with stack := []}

theorem operand (facts : Primitives p vm) (ok : Allowed p vm xs)
    (heightOk : height xs.toList.reverse = some 1) (s : State H) (log : History) (u : Value) :
    let before := Site.run (scalar p vm) xs (.live s log)
    let after := Site.run (scalar p vm) (clear xs) (.live (put s u) log)
    (∃ e h, before = .stop e h ∧ after = .stop e h) ∨
    ∃ t v h, Evaluation p vm (empty s) xs.toList.reverse t ∧ t.stack = [v] ∧
      before = .live (put {t with stack := s.stack} v) h ∧
      after = .live (put (put {t with stack := s.stack} u) v) h := by
  dsimp only
  rw [strip ok]
  have atBase : s = Hidden.save (empty s) s.stack := rfl
  have withU : put s u = Hidden.save (empty s) (u :: s.stack) := rfl
  have original := Hidden.expression facts heightOk ok.privateStack (empty s) log s.stack
  have marked := Hidden.expression facts heightOk ok.privateStack (empty s) log (u :: s.stack)
  rw [← atBase] at original
  rw [← withU] at marked
  rw [original,marked]
  cases out : Site.run (scalar p vm) xs (.live (empty s) log) with
  | stop e h => exact .inl ⟨e,h,rfl,rfl⟩
  | live t h =>
    obtain ⟨done,v,stack⟩ := Operands.result out facts heightOk
    refine .inr ⟨t,v,h,done,stack,?_⟩
    simp [Hidden.extend,Hidden.save,put,stack,empty]

-- A later operand may be a local read. In that case the dynamic
-- expression must leave that particular slot intact.
theorem kept {a : Image} {host : Host H} {i n : Nat}
    {s t : State H} {code : List Label} (privacy : Local.Private a host i n)
    (safe : ∀ cmd ∈ code, Local.unwritten n cmd)
    (done : Evaluation a.pool (host.vm i) s code t) : t.locals[n]? = s.locals[n]? := by
  induction done with
  | empty => rfl
  | @next l more u t k prior go ih =>
    have holds := Local.step_keeps privacy l u (safe l List.mem_cons_self)
    rw [go] at holds
    exact Eq.trans (show t.locals[n]? = u.locals[n]? from holds)
      (ih (fun cmd mem => safe cmd (List.mem_cons_of_mem _ mem)))

end Site.Exec.Stack.Moved
