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

private def coreCheck (a b : Body) (r : Links) (x y i j : Nat) (c : Change) :=
  c.valid && straight a (active a i) i x (beforeUse c.left c.consumer) &&
  straight b (active b j) j y (beforeUse c.right c.consumer) &&
  ending a b r i j c.consumer

def localOps (allow : Label → Bool) (c : Change) :=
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

private theorem use {c : Change} (closed : Closed r a b)
    (ok : coreCheck a b r x y i j c) (pass : localOps allow c)
    (standard : Rules p rt.vm (c.left ++ c.right)) (s : State H) (log : History)
    (ready : Ready c.source s) :
    Hop p rt a b r allow x y s log := by
  obtain ⟨ls,rs,kind,src⟩ := c
  have laws : Rules p rt.vm ls := fun k h => standard k (List.mem_append_left _ h)
  have laws' : Rules p rt.vm rs := fun k h => standard k (List.mem_append_right _ h)
  simp only [coreCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨valid,left⟩,right⟩,last⟩ := ok
  obtain ⟨progress,agree⟩ := Predicate.checked valid
  cases kind with
  | value =>
    simp only [localOps,words,Consumer.views,Use.last,List.append_nil,Bool.and_eq_true] at pass
    obtain ⟨xne,yne⟩ := progress.1 rfl
    exact together left right pass.1 pass.2
      (nonempty _ xne) (nonempty _ yne) closed last
      (exact_value laws laws' xne yne s log (fun v vs h => Option.some.inj (agree v (ready v vs h))))
  | discard =>
    have pass := Bool.and_eq_true_iff.mp pass
    exact together left right pass.1 pass.2 (by simp [beforeUse,words,Use.last])
      (by simp [beforeUse,words,Use.last]) closed last
      ((ignored laws s log).trans (ignored laws' s log).symm)
  | test l k =>
    simp only [ending,Bool.and_eq_true,Option.any_eq_true] at last
    obtain ⟨fall,d,read,e,read',jump⟩ := last
    simp only [localOps,words,Consumer.views,Use.last,List.all_append,List.all_cons,
      List.all_nil,Bool.and_true,Bool.and_eq_true] at pass
    obtain ⟨n,hn,h⟩ := through (located read) pass.1.2 left pass.1.1 laws s log
    obtain ⟨m,hm,g⟩ := through (located read') pass.2.2 right pass.2.1 laws' s log
    refine ⟨n,m,_,_,hn,hm,h,g,?_⟩
    have eq : decideEdge rt a i d (fun val => observe (.test l) (Predicate.apply ls val)) s log =
        decideEdge rt a i d (fun val => observe (.test k) (Predicate.apply rs val)) s log := by
      cases st : s.stack with
      | nil => simp [decideEdge,st]
      | cons val rest =>
        have same : observe (.test l) (Predicate.apply ls val) =
            observe (.test k) (Predicate.apply rs val) := agree val (ready _ _ st)
        simp only [decideEdge,st,same]
    rw [eq]
    exact edge closed fall jump rt s log _

-- A common successful producer establishes the input restriction.
-- Its exception can escape through the handlers at its own saved PC.
private def afterUse (pc : Nat) : Consumer → Nat
  | .test .. => pc + 2
  | _ => pc

private theorem returns {c : Change} (ok : coreCheck a b r x y i j c) :
    r (afterUse i c.consumer) (afterUse j c.consumer) := by
  have last := (Bool.and_eq_true_iff.mp ok).2
  cases h : c.consumer <;> simp [ending,h,afterUse] at last ⊢
  · exact last
  · exact last
  · exact last.1

def check (a b : Body) (r : Links) (x y i j : Nat) (c : Change) :=
  match c.source.code with
  | [] => coreCheck a b r x y i j c
  | [l] =>
    let op := Op.mk l x none
    let op' := Op.mk l y none
    decide (fetch a x = some op ∧ fetch b y = some op' ∧
      active a (nextPC op) = active a (afterUse i c.consumer) ∧
      active b (nextPC op') = active b (afterUse j c.consumer)) &&
      coreCheck a b r (nextPC op) (nextPC op') i j c
  | _ => false

def permits (allow : Label → Bool) (c : Change) :=
  c.source.code.all allow && localOps allow c

theorem sound {c : Change} {m : Nat} {args : List String} (closed : Closed r a b)
    (authorized : c.permitted m args p) (ok : check a b r x y i j c) (pass : permits allow c)
    (standard : Requires p rt.vm c) (s : State H) (log : History) :
    Hop p rt a b r allow x y s log := by
  simp only [permits,Bool.and_eq_true] at pass
  unfold check at ok
  split at ok
  · apply use closed ok pass.2 standard.1
    cases h : c.source <;> simp_all [Source.code,Ready,Source.admits]
  · rename_i l source
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨left,right,rows,rows'⟩,checked⟩ := ok
    have mem : l ∈ c.source.code := by simp [source]
    have allowed := List.all_eq_true.mp pass.1 l mem
    cases go : (step p rt.vm l s).2 with
    | stop e =>
      refine ⟨1,1,_,_,by decide,by decide,.cons left allowed .nil,.cons right allowed .nil,?_⟩
      simp only [tick,left,right,go,Exec.action,rows,rows']
      exact .finish (closed _ _ (returns checked)) _ _
    | take k t =>
      have ready := prepared (Bool.and_eq_true_iff.mp authorized).1 standard.2 mem go
      obtain ⟨n,m,u,v,_,_,a1,b1,last⟩ :=
        use closed checked pass.2 standard.1 t (record log (step p rt.vm l s).1) ready
      refine ⟨n+1,m+1,u,v,Nat.succ_pos _,Nat.succ_pos _,.cons left allowed ?_,.cons right allowed ?_,last⟩
      · simpa [tick,left,go,Exec.action] using a1
      · simpa [tick,right,go,Exec.action] using b1
  · contradiction

end Site.Exec.Pred
