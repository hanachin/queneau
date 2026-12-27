import BodyReads
import BodyFallthrough

/-! A short-circuit exit can rejoin any corresponding outer PCs.
    Keep both targets and the original operand stack on a taken edge.
    Only the fallthrough repeats the producer. The remainder of the
    method, including calls with blocks, is checked by the common plan. -/
namespace Site.Exec.Replay
open Flow Flow.Machine Site.Reads
variable {H : Type} {a b : Body} {r : Links} {p : Pool} {rt : Services H}
  {x y i j u v : Nat} {q : Change} {s : State H} {log : History} {allow : Label → Bool}

def check (a b : Body) (r : Links) (x y i j u v : Nat) (q : Change) :=
  r u v && v == j+2 &&
    straight a (active a u) i x q.tested &&
    straight b (active b v) j y q.before &&
    decide (active a (i+2) = active a u) &&
    (straight a (active a u) (q.afterRead u) (i+2) q.rest &&
     Skip.checkPath a u (q.afterRead u) q.trailer && Fallthrough.passes .truthy q.trailer) &&
    (Pred.target a i .ifFalse).any fun l => (Pred.target b j .ifNil).any (fun k => q.strong || r l k)

def permits (allow : Label → Bool) (q : Change) :=
  q.before.all allow && (q.rest.all allow && Skip.letsThrough allow q.trailer) && allow (plain "branchunless") && allow (plain "branchnil")

private theorem append {n m : Nat} {start via finish : Cursor H}
    (first : Path p rt a allow n start via) (last : Path p rt a allow m via finish) :
    Path p rt a allow (m+n) start finish := by
  induction first with
  | nil => exact last
  | cons h ok _ ih => exact .cons h ok (ih last)

private theorem twice {q : Change} (vm : Runtime H) (s : State H) (log : History) :
    along p vm q.before (.live s log) =
      scalar p vm (plain "dup") (along p vm q.initial (.live s log)) := by
  simp [Change.before,along]

private def retained (q : Change) (s : State H) (v : Value) :=
  if q.consumed then s else put s v

private theorem tested (pass : q.before.all allow) : q.tested.all allow := by
  unfold Change.tested
  split
  · simp [Change.before] at pass; exact List.all_eq_true.mpr pass.1
  · exact pass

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

private theorem cont (q : Change) {l k : Nat} {value : Value} (nf : value ≠ .bool false) (nn : value ≠ .nil)
    (s : State H) (log : History) (rt : Services H) :
    Pred.decideEdge rt a i l (Predicate.observe (.test .ifFalse)) (put (retained q s value) value) log =
      ⟨.pc (i+2) (retained q s value),log⟩ ∧
    Pred.decideEdge rt b j k (Predicate.observe (.test .ifNil)) (put (put s value) value) log =
      ⟨.pc (j+2) (put s value),log⟩ := by
  have truth : value.truth := by cases value <;> simp_all [Value.truth]
  simp [Pred.decideEdge,Predicate.observe,Predicate.Jump.name,branch,truth,nn,put]

theorem sound (closed : Closed r a b) (ok : check a b r x y i j u v q) (pass : permits allow q)
    (ready : Ready p rt.vm q s) (log : History) :
    Hop p rt a b r allow x y s log := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.any_eq_true] at ok
  simp only [permits,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨⟨fall,endPC⟩,left⟩,right⟩,activeEq⟩,suffix⟩,l,lt,k,kt,edge⟩ := ok
  subst v
  have rows := closed _ _ fall
  obtain ⟨n,hn,aPath⟩ := following p rt left (tested pass.1.1.1) s log
  obtain ⟨m,hm,bPath⟩ := following p rt right pass.1.1.1 s log
  rw [twice] at bPath
  cases done : along p rt.vm q.initial (.live s log) with
  | stop e h =>
    have ne : q.before ≠ [] := by simp [Change.before]
    have ne' : q.tested ≠ [] := by
      unfold Change.tested
      split
      · simp [Change.initial]
      · exact ne
    have stopped : along p rt.vm q.tested (.live s log) = .stop e h := by
      unfold Change.tested
      split
      · exact done
      · rw [twice,done]; rfl
    rw [stopped] at aPath
    rw [done] at bPath
    exact ⟨n,m,_,_,hn ne',hm ne,aPath,bPath,.finish rows _ _⟩
  | live t h =>
    obtain ⟨current,v,⟨nf,strong⟩,eq,hist,reload⟩ := replay ready done
    subst t h
    have copied : scalar p rt.vm (plain "dup") (.live (put current v) log) =
        .live (put (put current v) v) log := rfl
    have lhs : along p rt.vm q.tested (.live s log) = .live (put (retained q current v) v) log := by
      unfold Change.tested retained
      split
      · exact done
      · rw [twice,done,copied]
    rw [lhs] at aPath
    rw [done,copied] at bPath
    have lOp := Pred.located lt
    have rOp := Pred.located kt
    have old := Pred.snoc aPath rfl lOp pass.1.2
    have new := Pred.snoc bPath rfl rOp pass.2
    simp only [resume,Pred.jump_tick lOp,Pred.jump_tick rOp] at old new
    by_cases nil : v = .nil
    · subst v
      have weak : q.strong = false := Bool.eq_false_iff.mpr (fun h => strong h rfl)
      have kept : q.consumed = false := (Bool.or_eq_false_iff.mp weak).1
      simp only [retained,kept,Bool.false_eq_true,if_false] at old
      simp only [weak,Bool.false_or] at edge
      exact ⟨n+1,m+1,_,_,Nat.succ_pos _,Nat.succ_pos _,old,new,jump current log edge (by rw [activeEq];exact rows) rt⟩
    · obtain ⟨oldEnd,newEnd⟩ := cont q (a := a) (b := b) (i := i) (j := j) (l := l) (k := k) nf nil current log rt
      rw [oldEnd] at old
      rw [newEnd] at new
      obtain ⟨size,path⟩ := rest v (reload nil) suffix.1.1 pass.1.1.2.1
      obtain ⟨k,extra⟩ := Skip.through rt p (put current v) log suffix.1.2 pass.1.1.2.2 suffix.2
        (w := v) (tail := current.stack) rfl ⟨fun _ => nil,fun _ => nf⟩
      exact ⟨k+size+(n+1),m+1,_,_,by omega,Nat.succ_pos _,append old (append path extra),new,.pc fall⟩

end Site.Exec.Replay
