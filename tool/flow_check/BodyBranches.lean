import BodyPredicate

/-! A proof at the original word offsets. Check both outgoing edges
    and consume the condition before invoking the common interrupt
    service. The operands of 'branchif' and 'branchunless' can differ.
    A taken edge can never match a fallthrough. -/
namespace Site.Exec.Pred
open Flow Flow.Machine Predicate

variable {H : Type} {p : Pool} {rt : Services H} {a b : Body} {r : Links}
  {x y i j u v : Nat} {allow : Label → Bool} {s : State H} {log : History}

def branchOp (kind : Jump) (pc dest : Nat) : Op := ⟨plain kind.name,pc,some dest⟩

def target (b : Body) (pc : Nat) (kind : Jump) : Option Nat := do
  let op ← fetch b pc
  let dest ← op.dest
  guard (op = branchOp kind pc dest)
  return dest

theorem located {kind : Jump} (ok : target a i kind = some u) :
    fetch a i = some (branchOp kind i u) := by
  simp [target,Option.bind_eq_some_iff,guard] at ok
  exact ok.1

private theorem snoc {n : Nat} {start finish : Cursor H} {pc : Nat} {op : Op}
    (prior : Path p rt a allow n start finish)
    (atPC : finish = ⟨.pc pc s,log⟩)
    (read : fetch a pc = some op) (pass : allow op.label) :
    Path p rt a allow (n+1) start (tick p rt a finish) := by
  induction prior with
  | nil =>
    rw [atPC]
    exact .cons read pass .nil
  | cons first ok _ ih => exact .cons first ok (ih atPC)

def decideEdge (rt : Services H) (a : Body) (pc dest : Nat) (f : Value → Option Value)
    (s : State H) (log : History) : Cursor H :=
  match s.stack with
  | [] => ⟨.done .invalid,log⟩
  | v :: tail =>
    let rest := {s with stack := tail}
    match f v with
    | some tested =>
      let hist := Mark.poll (tested :: tail) :: log
      match rt.vm.interrupt rest with
      | .ok t => ⟨.pc dest t,hist⟩
      | .error e => finish (active a (pc+2)) hist e
    | none => ⟨.pc (pc+2) rest,log⟩

theorem jump_tick {kind : Jump} (read : fetch a i = some (branchOp kind i u))
    (p : Pool) (rt : Services H) (s : State H) (log : History) :
    tick p rt a ⟨.pc i s,log⟩ = decideEdge rt a i u (observe (.test kind)) s log := by
  have action : Flow.Machine.advance p rt.vm (plain kind.name) s =
      match s.stack with
      | [] => (false,Action.stop .invalid)
      | v :: rest =>
        let t := {s with stack := rest}
        if branch kind.name v then (true,applyEffect (rt.vm.interrupt t)) else (false,Action.take 1 t) := by
    cases kind <;> cases h : s.stack <;> simp [Flow.Machine.advance,plain,Jump.name,h]
  simp only [tick,read,branchOp,step,action,decideEdge]
  cases stack : s.stack with
  | nil => rfl
  | cons val tail =>
    by_cases h : branch kind.name val
    · cases eq : rt.vm.interrupt {s with stack := tail} <;>
        simp [h,eq,applyEffect,record,Exec.action,nextPC,plain,Predicate.observe]
    · simp [h,record,Exec.action,nextPC,plain,Predicate.observe]

theorem through {xs : List Unary} {k : Jump}
    (read : fetch a i = some (branchOp k i u)) (ok : allow (plain k.name))
    (code : straight a (active a i) i x (xs.flatMap Unary.code))
    (pass : (xs.flatMap Unary.code).all allow)
    (ops : Rules p rt.vm xs) (s : State H) (log : History) :
    ∃ n, 0 < n ∧ Path p rt a allow n ⟨.pc x s,log⟩
      (decideEdge rt a i u (fun val => observe (.test k) (Predicate.apply xs val)) s log) := by
  obtain ⟨n,pos,path⟩ := following p rt code pass s log
  rw [evaluated ops] at path
  cases stack : s.stack with
  | nil =>
    cases xs with
    | nil =>
      simp [straight] at code
      subst x
      change ∃ n, 0 < n ∧ Path _ _ _ _ _ _ (decideEdge rt a i u (observe (.test k)) s log)
      rw [← jump_tick read p]
      exact ⟨1,by decide,.cons read ok .nil⟩
    | cons u rest =>
      refine ⟨n,pos (nonempty _ (by simp)),?_⟩
      simpa [stack,exit,resume,finish,decideEdge] using path
  | cons val tail =>
    simp only [exit,stack,resume] at path
    have last := snoc path rfl read ok
    rw [jump_tick read] at last
    exact ⟨_,Nat.succ_pos _,by simpa [decideEdge,stack] using last⟩


private theorem edge (closed : Closed r a b) (fall : r (i+2) (j+2)) (jump : r u v)
    (rt : Services H) (s : State H) (log : History) (f : Value → Option Value) :
    Aligned r (decideEdge rt a i u f s log) (decideEdge rt b j v f s log) := by
  unfold decideEdge
  split
  · exact .done
  split
  · dsimp only
    split
    · exact .pc jump
    · exact .finish (closed _ _ fall) _ _
  · exact .pc fall

def ending (a b : Body) (r : Links) (i j : Nat) : Consumer → Bool
  | .test l k => r (i+2) (j+2) && (target a i l).any fun u => (target b j k).any (r u)
  | _ => r i j

def beforeUse (xs : List Unary) : Consumer → List Label
  | .discard => words xs .discard
  | _ => xs.flatMap Unary.code

def check (a b : Body) (r : Links) (x y i j : Nat) (c : Change) :=
  c.valid && straight a (active a i) i x (beforeUse c.left c.consumer) &&
  straight b (active b j) j y (beforeUse c.right c.consumer) &&
  ending a b r i j c.consumer

def permits (allow : Label → Bool) (c : Change) :=
  (words c.left c.consumer.views.1).all allow && (words c.right c.consumer.views.2).all allow

private theorem together {xs ys : List Label} (left : straight a (active a i) i x xs)
    (right : straight b (active b j) j y ys) (a1 : xs.all allow) (a2 : ys.all allow)
    (l : xs ≠ []) (k : ys ≠ []) (closed : Closed r a b) (next : r i j)
    (eq : along p rt.vm xs (.live s log) = along p rt.vm ys (.live s log)) :
    Hop p rt a b r allow x y s log := by
  obtain ⟨n,hn,path⟩ := following p rt left a1 s log
  obtain ⟨m,hm,path'⟩ := following p rt right a2 s log
  refine ⟨n,m,_,_,hn l,hm k,path,path',?_⟩
  rw [eq]
  cases along p rt.vm ys (.live s log) with
  | live => exact .pc next
  | stop => exact .finish (closed _ _ next) _ _

theorem sound {c : Change} (closed : Closed r a b)
    (ok : check a b r x y i j c) (localOps : permits allow c)
    (standard : Rules p rt.vm (c.left ++ c.right)) (s : State H) (log : History) :
    Hop p rt a b r allow x y s log := by
  obtain ⟨ls,rs,kind⟩ := c
  have laws : Rules p rt.vm ls := fun k h => standard k (List.mem_append_left _ h)
  have laws' : Rules p rt.vm rs := fun k h => standard k (List.mem_append_right _ h)
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨valid,left⟩,right⟩,last⟩ := ok
  obtain ⟨progress,agree⟩ := Predicate.checked valid
  cases kind with
  | value =>
    simp only [permits,words,Consumer.views,Use.last,List.append_nil,Bool.and_eq_true] at localOps
    obtain ⟨xne,yne⟩ := progress.1 rfl
    exact together left right localOps.1 localOps.2
      (nonempty _ xne) (nonempty _ yne) closed last
      (exact_value laws laws' (fun v => Option.some.inj (agree v)) xne yne s log)
  | discard =>
    have pass := Bool.and_eq_true_iff.mp localOps
    exact together left right pass.1 pass.2 (by simp [beforeUse,words,Use.last])
      (by simp [beforeUse,words,Use.last]) closed last
      ((ignored laws s log).trans (ignored laws' s log).symm)
  | test l k =>
    simp only [ending,Bool.and_eq_true,Option.any_eq_true] at last
    obtain ⟨fall,d,read,e,read',jump⟩ := last
    simp only [permits,words,Consumer.views,Use.last,List.all_append,List.all_cons,
      List.all_nil,Bool.and_true,Bool.and_eq_true] at localOps
    obtain ⟨n,hn,h⟩ := through (located read) localOps.1.2 left localOps.1.1 laws s log
    obtain ⟨m,hm,g⟩ := through (located read') localOps.2.2 right localOps.2.1 laws' s log
    refine ⟨n,m,_,_,hn,hm,h,g,?_⟩
    have eq : (fun v => Predicate.observe (.test l) (Predicate.apply ls v)) =
        fun v => Predicate.observe (.test k) (Predicate.apply rs v) := funext agree
    rw [eq]
    exact edge closed fall jump rt s log _

end Site.Exec.Pred
