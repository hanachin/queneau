import DecisionStep

/-! Every step of a proposed path corresponds to one projected
    transition. Neither a successful producer nor a nonempty operand
    stack is assumed at entry. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Stack Jumps Elision

def follow : List Cell → Spot → Option Spot
  | [], z => some z
  | c::cs, z =>
    if c.pc == z.pc then (c.move z.stack).bind (follow cs) else none

-- At a shared PC the paths on one side may reach a branch with
-- different inputs. Only a path taking the edge can owe a check.
def polls : List Cell → List Token → List Nat
  | [], _ => []
  | c::cs, xs =>
    let rest := match c.move xs with
      | none => []
      | some n => polls cs n.stack
    if c.taken xs then c.pc :: rest else rest

def Cut.takenPolls (left : Bool) (d : Cut) : List Nat :=
  (d.paths.flatMap fun path => Decision.polls (path.side left) [path.input]).eraseDups

def verified (args : List String) (p : Pool) (a : Body) (m d : List Nat)
    (cs : List Cell) (xs : List Token) :=
  cs.all (valid args p a m d) && (polls cs xs).all d.contains

def realize {H : Type} (i : Nat) (rest : List (Saved H)) (s : State H)
    (w : Value) (log : History) (z : Spot) :=
  here i rest z.pc (build s w z.stack) log

variable {H : Type} {a : Image} {i pc : Nat} {host : Host H} {mask : Masks}
  {due : List Nat} {init : Process H} {rest : List (Saved H)}
  {s : State H} {w : Value} {log : History} {args : List String}
  {cs : List Cell} {z target : Spot}

theorem follow_sound (frame : Frame a host mask init i due)
    (seen : Jumps.Reaches a host mask init (realize i rest s w log z))
    (ok : verified args a.pool (atIndex a i) (mask i) due cs z.stack)
    (pass : ∀ c ∈ cs, permit a host i c)
    (law : ∀ c ∈ cs, promise a.pool (host.vm i) c)
    (done : follow cs z = some target) :
    walk (projected a host mask) cs.length (realize i rest s w log z) =
      realize i rest s w log target := by
  induction cs generalizing z with
  | nil =>
    cases done
    rfl
  | cons c cs ih =>
    simp only [follow] at done
    split at done
    · rename_i same
      obtain ⟨n,move,next⟩ := Option.bind_eq_some_iff.mp done
      simp only [verified,List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨⟨first,more⟩,owed⟩ := ok
      have needed : (c.taken z.stack → due.contains c.pc) ∧
          (polls cs n.stack).all due.contains := by
        cases h : c.taken z.stack <;> simp [polls,h,move] at owed ⊢ <;> exact owed
      obtain ⟨p,stk⟩ := z
      change (c.pc == p) = true at same
      have eq := beq_iff_eq.mp same
      subst p
      have one : projected a host mask (realize i rest s w log ⟨c.pc,stk⟩) =
          realize i rest s w log n :=
        perform frame seen first needed.1 (pass c List.mem_cons_self) (law c List.mem_cons_self) move
      rw [List.length_cons,walk,one]
      exact ih (seen.after one) (Bool.and_eq_true_iff.mpr ⟨more,needed.2⟩) (fun x h => pass x (List.mem_cons_of_mem c h))
        (fun x h => law x (List.mem_cons_of_mem c h)) next
    · contradiction

-- With no producer, underflow must agree as well. At these specific
-- heads the empty stack goes directly to invalid, on both sides.
def consumes (a : Body) (pc : Nat) :=
  (fetch a pc).any fun op =>
    decide (op.label = plain "dup" ∨ op.label = plain "branchif" ∨ op.label = plain "branchunless" ∨
      op.label = plain "branchnil")

theorem underflow (ca : ControlsAt a host i)
    (ok : consumes (atIndex a i) pc) (empty : s.stack = []) :
    projected a host mask (here i rest pc s log) = ⟨i,rest,⟨.done .invalid,log⟩⟩ := by
  simp only [consumes,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨l,p,d⟩,read,shape⟩ := ok
  change l = _ ∨ l = _ ∨ l = _ ∨ l = _ at shape
  have pass : host.router.allow a.pool i l :=
    ca l (by rcases shape with rfl | rfl | rfl | rfl <;> decide)
  rcases shape with rfl | rfl | rfl | rfl <;> unfold plain at pass <;>
    simp only [projected,here,relog,Stack.advance,read,pass,if_true,tick,service,step,plain,
      Machine.advance,empty,action,finish,record] <;> split <;> rfl

-- When a branch replaces ! or vice versa, ! is allowed to consume
-- an empty input only under its checked operator contract.
def headOK (a : Body) (m : List Nat) (pc : Nat) (d : Cut) :=
  consumes a pc || (d.negates && !m.contains pc &&
    decide (fetch a pc = some ⟨Predicate.Unary.negate.call,pc,none⟩))

theorem empty_head {d : Cut} (ca : ControlsAt a host i)
    (pass : d.labelsOK (fun l => host.router.allow a.pool i l && Elision.visible l))
    (law : d.requires a.pool (host.vm i))
    (ok : headOK (atIndex a i) (mask i) pc d) (empty : s.stack = []) :
    projected a host mask (here i rest pc s log) = ⟨i,rest,⟨.done .invalid,log⟩⟩ := by
  rcases Bool.or_eq_true_iff.mp ok with basic | neg
  · exact underflow ca basic empty
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at neg
  obtain ⟨⟨used,off⟩,read⟩ := neg
  obtain ⟨c,mem,label⟩ := List.any_eq_true.mp used
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 c mem
  rw [beq_iff_eq.mp label] at yes
  have allow : host.router.allow a.pool i Predicate.Unary.negate.call := (Bool.and_eq_true_iff.mp yes).1
  have rules : Pred.Rules a.pool (host.vm i) [.negate] := by
    intro op h
    rw [List.mem_singleton.mp h]
    exact law.2.1 used
  have eq := Pred.evaluated rules s log
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Pred.exit,empty,
    List.isEmpty_cons,Bool.false_eq_true,if_false] at eq
  change scalar a.pool (host.vm i) Predicate.Unary.negate.call (.live s log) = .stop .invalid log at eq
  rw [visibleStep off read allow]
  simp only [tick,read,service,scalar] at eq ⊢
  cases go : (step a.pool (host.vm i) Predicate.Unary.negate.call s).2 with
  | take => simp [go] at eq
  | stop err =>
    simp [go] at eq
    obtain ⟨rfl,h⟩ := eq
    simp only [action,h,finish]

-- Permissions and operator laws are collected once for the whole
-- finite table. They must apply to every cell on the selected path.
theorem permissions {d : Cut} {path : Path} {left : Bool}
    (pass : d.labelsOK (fun l => host.router.allow a.pool i l && Elision.visible l))
    (mem : path ∈ d.paths) :
    ∀ c ∈ path.side left, permit a host i c := by
  intro c h
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2
  have hit : c ∈ d.cells left := List.mem_flatMap.mpr ⟨_,mem,h⟩
  exact all c (by cases left <;> simp [Cut.used,hit])

theorem promises {d : Cut} {path : Path} {left : Bool}
    (law : d.requires a.pool (host.vm i)) (mem : path ∈ d.paths) :
    ∀ c ∈ path.side left, promise a.pool (host.vm i) c := by
  intro c h
  have hit : c ∈ d.cells left := List.mem_flatMap.mpr ⟨_,mem,h⟩
  have contains : c ∈ d.used := by cases left <;> simp [Cut.used,hit]
  exact ⟨fun neg => law.2.1 (List.any_eq_true.mpr ⟨c,contains,by simp [neg]⟩),law.2.2 c contains⟩

end Site.Exec.Decision
