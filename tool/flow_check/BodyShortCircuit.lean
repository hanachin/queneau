import BodyReadChain

/-! A short-circuit exit can rejoin any corresponding outer PCs.
    Keep both targets and the original operand stack on a taken edge.
    Only the fallthrough repeats the producer. The remainder of the
    method, including calls with blocks, is checked by the common plan. -/
namespace Site.Exec.Replay
open Flow Flow.Machine Site.Reads
variable {H : Type} {a b : Body} {r : Links} {p : Pool} {rt : Services H}
  {x y i j u v : Nat} {q : Change} {s : State H} {log : History} {allow : Label → Bool}

def check (a b : Body) (r : Links) (x y i j u v : Nat) (q : Change) :=
  q.legal && r u v && v == j+2 &&
    Chain.verify a b r (active a u) (active b v) i j q.base x y [] q.tested q.before q.gates &&
    decide (active a (i+2) = active a u) &&
    (straight a (active a u) (q.afterRead u) (i+2) q.rest &&
     Skip.checkPath a u (q.afterRead u) q.trailer && Fallthrough.passes q.onFallthrough q.trailer) &&
    (Pred.target a i .ifFalse).any fun l => (Pred.target b j .ifNil).any (fun k => q.strong || r l k)

def permits (allow : Label → Bool) (q : Change) :=
  (Chain.permits allow q.base false q.gates && Chain.permits allow q.base true q.gates) &&
    q.tested.all allow && (q.before.all allow && (q.rest.all allow && Skip.letsThrough allow q.trailer) &&
    allow (plain "branchunless") && allow (plain "branchnil"))

private theorem twice {q : Change} (vm : Runtime H) (s : State H) (log : History) :
    along p vm q.before (.live s log) =
      scalar p vm (plain "dup") (along p vm q.initial (.live s log)) := by
  simp [Change.before,along]

private def retained (q : Change) (s : State H) (v : Value) :=
  if q.consumed then s else put s v

-- Every truthy value gives the same Boolean when tested by the
-- supported operators. With no operator, only truthiness is observed.
private theorem truthy_test (xs : List Predicate.Unary) {v : Value} (nn : v ≠ .nil)
    (nf : v ≠ .bool false) : (Predicate.apply xs v).truth = (Predicate.apply xs (.integer 0)).truth := by
  cases xs with
  | nil => cases v <;> simp_all [Predicate.apply,Value.truth]
  | cons u rest =>
    have eq : u.test v = u.test (.integer 0) := by
      cases u <;> rcases v with _ | ⟨_ | _⟩ | _ | _ <;> first | rfl | contradiction
    simp only [Predicate.apply,eq]

theorem nil_exit (ok : q.legal) (given : Accept q.post .nil) :
    q.strong = false ∧ q.consumed = false ∧ q.filters = [] := by
  cases permit : q.allowFalse <;> cases consumed : q.consumed <;>
    simp [Accept,Change.post,Change.strong,Contracts.Return.info,Facts.Info.ok,
      Change.legal,permit,consumed] at given ok ⊢
  cases e : q.excludeNil <;> simp [e] at given ⊢
  exact ok

theorem falls {v : Value} (ok : q.legal) (given : Accept q.post v) (nn : v ≠ .nil) :
    (Predicate.apply q.filters v).truth ∧ q.onFallthrough.info.ok v := by
  cases permit : q.allowFalse with
  | true =>
    simp [Change.onFallthrough,permit,Contracts.Return.info,Facts.Info.ok,nn]
    cases h : q.consumed <;> simp [Change.legal,h,permit] at ok
    by_cases f : v = .bool false
    · exact f ▸ ok.2
    · rw [truthy_test _ nn f]; exact ok.1
  | false =>
    have nf : v ≠ .bool false := by
      cases strong : q.strong <;>
        simp [Accept,Change.post,Contracts.Return.info,Facts.Info.ok,permit,strong,nn] at given
      all_goals exact given
    refine ⟨?_,fun _ => nn,fun _ => nf⟩
    rw [truthy_test _ nn nf]
    cases h : q.consumed <;> simp [Change.legal,h,permit] at ok
    · rw [ok]; rfl
    · exact ok

private theorem rest {q : Change} (value : Value)
    (reload : along p rt.vm q.again (.live s log) = .live (put s value) log)
    {rows : List Handler} (code : straight a rows u (i+2) q.rest) (allowed : q.rest.all allow) :
    ∃ n, Path p rt a allow n ⟨.pc (i+2) (retained q s value),log⟩ ⟨.pc u (put s value),log⟩ := by
  obtain ⟨n,_,path⟩ := following p rt code allowed (retained q s value) log
  cases mode : q.consumed with
  | true =>
    simp only [Change.rest,retained,mode,if_true,reload,resume] at path
    exact ⟨n,by simpa [retained,mode,resume] using path⟩
  | false =>
    simp only [Change.rest,retained,mode,Bool.false_eq_true,if_false] at path
    have pop : scalar p rt.vm (plain "pop") (.live (put s value) log) = .live s log := by cases s; rfl
    change Path _ _ _ _ _ _ (resume _ _ (along _ _ q.again (scalar _ _ (plain "pop") _))) at path
    rw [pop,reload] at path
    exact ⟨n,by simpa [retained,mode,resume] using path⟩

private theorem jump {l k : Nat} (s : State H) (log : History) (edge : r l k)
    (rows : Rows r (active a (i+2)) (active b (j+2))) (rt : Services H) :
    Aligned r
      (Pred.decideEdge rt a i l (Predicate.observe (.test .ifFalse)) (put (put s .nil) .nil) log)
      (Pred.decideEdge rt b j k (Predicate.observe (.test .ifNil)) (put (put s .nil) .nil) log) := by
  simp [Pred.decideEdge,Predicate.observe,Predicate.Jump.name,branch,Value.truth,put]
  split
  · exact .pc edge
  · exact .finish rows _ _

private theorem cont (q : Change) {l k : Nat} {value : Value} (truth : (Predicate.apply q.filters value).truth) (nn : value ≠ .nil)
    (s : State H) (log : History) (rt : Services H) :
    Pred.decideEdge rt a i l (Predicate.observe (.test .ifFalse)) (put (retained q s value) (Predicate.apply q.filters value)) log =
      ⟨.pc (i+2) (retained q s value),log⟩ ∧
    Pred.decideEdge rt b j k (Predicate.observe (.test .ifNil)) (put (put s value) value) log =
      ⟨.pc (j+2) (put s value),log⟩ := by
  simp [Pred.decideEdge,Predicate.observe,Predicate.Jump.name,branch,truth,nn,put]

theorem sound (closed : Closed r a b) (ok : check a b r x y i j u v q) (pass : permits allow q)
    (ready : Ready p rt.vm q s) (log : History) :
    Hop p rt a b r allow x y s log := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.any_eq_true] at ok
  simp only [permits,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨⟨legal,fall⟩,endPC⟩,both⟩,activeEq⟩,suffix⟩,l,lt,k,kt,edge⟩ := ok
  obtain ⟨⟨⟨extra,extra'⟩,passed⟩,pass⟩ := pass
  subst v
  have rows := closed _ _ fall
  rcases Chain.through ready rows both passed pass.1.1.1 extra extra' log with
    early|⟨⟨n,hn,aPath⟩,m,hm,bPath⟩
  · exact early
  rw [twice] at bPath
  cases done : along p rt.vm q.initial (.live s log) with
  | stop e h =>
    have ne : q.before ≠ [] := by simp [Change.before]
    have ne' : q.tested ≠ [] := by
      unfold Change.tested Change.operand
      split <;> simp [Change.initial,Change.before]
    have input : along p rt.vm q.operand (.live s log) = .stop e h := by
      unfold Change.operand
      split
      · exact done
      · rw [twice,done]; rfl
    have stopped : along p rt.vm q.tested (.live s log) = .stop e h := by
      unfold Change.tested along
      rw [List.foldl_append]
      change along p rt.vm _ (along _ _ q.operand _) = _
      rw [input,Site.Exec.stopped]
    rw [stopped] at aPath
    rw [done] at bPath
    exact ⟨n,m,_,_,hn ne',hm ne,aPath,bPath,.finish rows _ _⟩
  | live t h =>
    obtain ⟨current,v,given,eq,hist,reload⟩ := replay ready done
    subst t h
    have copied : scalar p rt.vm (plain "dup") (.live (put current v) log) =
        .live (put (put current v) v) log := rfl
    have input : along p rt.vm q.operand (.live s log) = .live (put (retained q current v) v) log := by
      unfold Change.operand retained
      split
      · exact done
      · rw [twice,done,copied]
    have lhs : along p rt.vm q.tested (.live s log) =
        .live (put (retained q current v) (Predicate.apply q.filters v)) log := by
      unfold Change.tested along
      rw [List.foldl_append]
      change along p rt.vm _ (along _ _ q.operand _) = _
      rw [input,Pred.evaluated ready.1.1]
      rfl
    rw [lhs] at aPath
    rw [done,copied] at bPath
    have lOp := Pred.located lt
    have rOp := Pred.located kt
    have old := Pred.snoc aPath rfl lOp pass.1.2
    have new := Pred.snoc bPath rfl rOp pass.2
    simp only [resume,Pred.jump_tick lOp,Pred.jump_tick rOp] at old new
    by_cases nil : v = .nil
    · subst v
      obtain ⟨weak,kept,empty⟩ := nil_exit legal given
      simp only [retained,kept,Bool.false_eq_true,if_false,empty,Predicate.apply] at old
      simp only [weak,Bool.false_or] at edge
      exact ⟨n+1,m+1,_,_,Nat.succ_pos _,Nat.succ_pos _,old,new,jump current log edge (by rw [activeEq];exact rows) rt⟩
    · obtain ⟨truth,post⟩ := falls legal given nil
      obtain ⟨oldEnd,newEnd⟩ := cont q (a := a) (b := b) (i := i) (j := j) (l := l) (k := k) truth nil current log rt
      rw [oldEnd] at old
      rw [newEnd] at new
      obtain ⟨size,path⟩ := rest v (reload nil) suffix.1.1 pass.1.1.2.1
      obtain ⟨k,extra⟩ := Skip.through rt p (put current v) log suffix.1.2 pass.1.1.2.2 suffix.2
        (w := v) (tail := current.stack) rfl post
      exact ⟨k+size+(n+1),m+1,_,_,by omega,Nat.succ_pos _,old.append (path.append extra),new,.pc fall⟩

end Site.Exec.Replay
