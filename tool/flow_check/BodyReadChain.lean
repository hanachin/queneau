import BodyReads
import BodyFallthrough

/-! Interleave a straight receiver evaluation with tests and repeated
    evaluations of its prefixes. The prefix is measured from the same
    initial state at every checkpoint. No fact about a later value can
    justify skipping an earlier branch. -/
namespace Site.Exec.Replay.Chain
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {a : Body} {allow : Label → Bool} {rt : Services H}
    {rows : List Handler} {i u : Nat} {s t : State H} {log hist : History}
    {q : Change} {ls pre : List Label} {after : Bool}

def endPC (i : Nat) (ls : List Label) :=
  ls.foldl (fun pc l => nextPC ⟨l,pc,none⟩) i

variable {b : Body} {r : Links} {rows' : List Handler} {j w : Nat} {rs : List Label}

def afterGate (g : Gate) (base : Input) (after : Bool) (pc : Nat) :=
  endPC (pc+3) (g.restore base after)

def side (a : Body) (rows : List Handler) (i : Nat) (part : List Label)
    (g : Gate) (base : Input) (after : Bool) :=
  let j := endPC i part
  straight a rows j i part &&
    Skip.checkPath a (j+3) j [g.jump after] &&
    straight a rows (afterGate g base after j) (j+3) (g.restore base after)

-- A nullable prefix can jump early. Its targets must be in the same
-- relation as every other branch, even when the final test cannot jump.
def exits (a b : Body) (r : Links) (rows rows' : List Handler) (g : Gate) (i j : Nat) :=
  decide (g.post ≠ .nonFalse) ||
    (decide (active a (i+3) = rows ∧ active b (j+3) = rows') &&
      (Pred.target a (i+1) (g.jump false)).any fun x =>
        (Pred.target b (j+1) (g.jump true)).any (fun y => r x y))

def verify (a b : Body) (r : Links) (rows rows' : List Handler) (u w : Nat) (base : Input) :
    Nat → Nat → List Label → List Label → List Label → List Gate → Bool
  | i,j,_,ls,rs,[] => straight a rows u i ls && straight b rows' w j rs
  | i,j,pre,ls,rs,g :: gs =>
    let full := (g.read base).initial
    let count := full.length - pre.length
    let part := ls.take count
    let x := endPC i part
    let y := endPC j part
    decide (part ≠ [] ∧ pre ++ part = full ∧ rs.take count = part) &&
      side a rows i part g base false && side b rows' j part g base true &&
      exits a b r rows rows' g x y &&
      verify a b r rows rows' u w base (afterGate g base false x) (afterGate g base true y)
        full (ls.drop count) (rs.drop count) gs

def permits (allow : Label → Bool) (base : Input) (after : Bool) (gs : List Gate) :=
  gs.all fun g => (g.inserted base after).all allow

theorem weaken {base : Input} {gs : List Gate} {other : Label → Bool}
    (lift : ∀ l, allow l → other l) (given : permits allow base after gs) :
    permits other base after gs := by
  simp only [permits,List.all_eq_true] at given ⊢
  exact fun g mem l h => lift l (given g mem l h)

private theorem inserted {g : Gate} {v : Value}
    (miss : Fallthrough.passes (g.read q.base).onFallthrough [g.jump after])
    (again : along p rt.vm (g.read q.base).again (.live s log) = .live (put s v) log)
    (post : Accept (g.read q.base).onFallthrough v)
    (test : Skip.checkPath a (i+3) i [g.jump after])
    (restore : straight a rows u (i+3) (g.restore q.base after))
    (pass : (g.inserted q.base after).all allow) :
    ∃ n, Path p rt a allow n ⟨.pc i (put s v),log⟩ ⟨.pc u (put s v),log⟩ := by
  simp only [Gate.inserted,List.all_append,Bool.and_eq_true] at pass
  have checks : Skip.letsThrough allow [g.jump after] := by
    simpa [Skip.letsThrough] using pass.1
  obtain ⟨n,branch⟩ := Skip.through rt p (put s v) log test checks miss
    (w := v) (tail := s.stack) rfl post
  obtain ⟨m,_,repeated⟩ := following p rt restore pass.2 (put s v) log
  have same : along p rt.vm (g.restore q.base after) (.live (put s v) log) = .live (put s v) log := by
    unfold Gate.restore
    split
    · have pop : scalar p rt.vm (plain "pop") (.live (put s v) log) = .live s log := by cases s; rfl
      change along p rt.vm _ (scalar p rt.vm (plain "pop") _) = _
      rw [pop,again]
    · rfl
  rw [same] at repeated
  exact ⟨m+n,branch.append repeated⟩

private theorem split_at (p : Pool) (vm : Runtime H) (ls : List Label) (d : Nat) (start : Batch H) :
    along p vm ls start = along p vm (ls.drop d) (along p vm (ls.take d) start) := by
  conv => lhs; rw [← List.take_append_drop d ls]
  simp only [along,List.foldl_append]


private theorem reached {g : Gate} {base : Input} {l : Nat}
    (test : Skip.checkPath a (i+3) i [g.jump after])
    (target : Pred.target a (i+1) (g.jump after) = some l)
    (pass : (g.inserted base after).all allow) (s : State H) (log : History)
    (p : Pool) (rt : Services H) :
    Path p rt a allow 2 ⟨.pc i (put s .nil),log⟩
      (Pred.decideEdge rt a (i+1) l (Predicate.observe (.test (g.jump after)))
        (put (put s .nil) .nil) log) := by
  have dup := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
  simp only [Gate.inserted,Fallthrough.test,List.cons_append,List.nil_append,List.all_cons,
    Bool.and_eq_true] at pass
  refine .cons dup pass.1 ?_
  have launch : tick p rt a ⟨.pc i (put s .nil),log⟩ =
      ⟨.pc (i+1) (put (put s .nil) .nil),log⟩ := by
    simp [tick,dup,step,advance,plain,record,action,nextPC,put]
  rw [launch,← Pred.jump_tick (Pred.located target) p]
  exact .cons (Pred.located target) pass.2.1 .nil

private theorem early {g : Gate} {base : Input} (matchRows : Rows r rows rows')
    (post : Accept (g.read base).post .nil)
    (valid : exits a b r rows rows' g i j)
    (lt : Skip.checkPath a (i+3) i [g.jump false]) (rt' : Skip.checkPath b (j+3) j [g.jump true])
    (lp : (g.inserted base false).all allow) (rp : (g.inserted base true).all allow)
    (s : State H) (log : History) (p : Pool) (rt : Services H) :
    Hop p rt a b r allow i j (put s .nil) log := by
  have nullable : g.post = .nonFalse := by
    cases h : g.post <;> simp [Gate.read_post,Accept,h,Contracts.Return.info,Facts.Info.ok] at post ⊢
  simp only [exits,nullable,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at valid
  obtain ⟨⟨left,right⟩,l,t1,k,t2,edge⟩ := valid
  refine ⟨2,2,_,_,by decide,by decide,reached lt t1 lp s log p rt,reached rt' t2 rp s log p rt,?_⟩
  have poll : ∀ after, Predicate.observe (.test (g.jump after)) .nil = some .nil := by
    intro after
    unfold Gate.jump
    split <;> rfl
  simp only [Pred.decideEdge,put,poll,left,right]
  split
  · exact .pc edge
  · exact .finish matchRows _ _

private theorem nonNil {g : Gate} {base : Input} {v : Value}
    (post : Accept (g.read base).post v) (nn : v ≠ .nil) :
    Accept (g.read base).onFallthrough v := by
  rw [Gate.read_post] at post
  cases h : g.post <;>
    simp [Accept,Gate.read,Change.onFallthrough,h,Contracts.Return.info,Facts.Info.ok,nn] at post ⊢
  all_goals exact post

-- Either a pair of paths reaches an interrupt, exception or linked
-- early continuation, or both implement the uninterrupted evaluation.
def Completes (p : Pool) (rt : Services H) (a : Body) (allow : Label → Bool)
    (rows : List Handler) (i u : Nat) (ls : List Label) (s : State H) (log : History) :=
  ∃ n, (ls ≠ [] → 0 < n) ∧ Path p rt a allow n ⟨.pc i s,log⟩
    (resume rows u (along p rt.vm ls (.live s log)))

private theorem prepend {x y n m : Nat} {s t : State H} {log hist : History}
    (l : Path p rt a allow n ⟨.pc x s,log⟩ ⟨.pc i t,hist⟩)
    (k : Path p rt b allow m ⟨.pc y s,log⟩ ⟨.pc j t,hist⟩)
    (h : Hop p rt a b r allow i j t hist) : Hop p rt a b r allow x y s log := by
  obtain ⟨n',m',_,_,hn,hm,p1,p2,out⟩ := h
  exact ⟨n'+n,m'+m,_,_,by omega,by omega,l.append p1,k.append p2,out⟩

private theorem walk {gs : List Gate} (ready : Ready p rt.vm q s)
    (subset : ∀ g ∈ gs, g ∈ q.gates) (matchRows : Rows r rows rows')
    (code : verify a b r rows rows' u w q.base i j pre ls rs gs)
    (left : ls.all allow) (right : rs.all allow)
    (lp : permits allow q.base false gs) (rp : permits allow q.base true gs)
    (ran : along p rt.vm pre (.live s log) = .live t hist) :
    Hop p rt a b r allow i j t hist ∨
    (Completes p rt a allow rows i u ls t hist ∧ Completes p rt b allow rows' j w rs t hist) := by
  induction gs generalizing i j pre ls rs t hist with
  | nil =>
    obtain ⟨l,k⟩ := Bool.and_eq_true_iff.mp code
    exact .inr ⟨following p rt l left t hist,following p rt k right t hist⟩
  | cons g gs ih =>
    simp only [verify,side,Bool.and_eq_true,decide_eq_true_eq] at code
    obtain ⟨⟨⟨⟨⟨ne,full,same⟩,⟨part,test⟩,reload⟩,⟨other,test'⟩,reload'⟩,ends⟩,rest⟩ := code
    simp only [permits,List.all_cons,Bool.and_eq_true] at lp rp
    let d := (g.read q.base).initial.length - pre.length
    rw [← List.take_append_drop d ls,List.all_append,Bool.and_eq_true] at left
    rw [← List.take_append_drop d rs,List.all_append,Bool.and_eq_true,same] at right
    obtain ⟨n,pos,path⟩ := following p rt part left.1 t hist
    obtain ⟨m,pos',path'⟩ := following p rt other right.1 t hist
    have hn := pos ne
    have hm := pos' ne
    unfold Completes
    rw [split_at p rt.vm ls d,split_at p rt.vm rs d,same]
    cases h : along p rt.vm (ls.take d) (.live t hist) with
    | stop e h' =>
      rw [h] at path path'
      exact .inl ⟨n,m,_,_,hn,hm,path,path',.finish matchRows _ _⟩
    | live t' hist' =>
      rw [h] at path path'
      have prior : along p rt.vm (g.read q.base).initial (.live s log) = .live t' hist' := by
        rw [← full]
        unfold along
        rw [List.foldl_append]
        change along p rt.vm (ls.take d) (along p rt.vm pre _) = _
        rw [ran,h]
      have mem := subset g List.mem_cons_self
      obtain ⟨clean,miss⟩ := ready.1.2.2 g mem
      obtain ⟨v,post,eq,histEq,again⟩ := unchanged ⟨clean,prefixOK ready mem⟩ prior
      subst t' hist'
      by_cases nil : v = .nil
      · subst v
        exact .inl (prepend path path' (early matchRows post ends test test' lp.1 rp.1 s log p rt))
      have falls := nonNil post nil
      obtain ⟨n',bridge⟩ := inserted (miss false) again falls test reload lp.1
      obtain ⟨m',bridge'⟩ := inserted (miss true) again falls test' reload' rp.1
      have aStart := path.append bridge
      have bStart := path'.append bridge'
      rcases ih (fun r hr => subset r (List.mem_cons_of_mem _ hr)) rest left.2 right.2 lp.2 rp.2 prior with
        found|⟨⟨k,_,tail⟩,l,_,tail'⟩
      · exact .inl (prepend aStart bStart found)
      · exact .inr ⟨⟨k+(n'+n),fun _ => by omega,aStart.append tail⟩,
          l+(m'+m),fun _ => by omega,bStart.append tail'⟩

theorem through (ready : Ready p rt.vm q s) (matchRows : Rows r rows rows')
    (code : verify a b r rows rows' u w q.base i j [] ls rs q.gates)
    (left : ls.all allow) (right : rs.all allow)
    (lp : permits allow q.base false q.gates) (rp : permits allow q.base true q.gates)
    (log : History) : Hop p rt a b r allow i j s log ∨
    (Completes p rt a allow rows i u ls s log ∧ Completes p rt b allow rows' j w rs s log) :=
  walk ready (fun _ h => h) matchRows code left right lp rp rfl

end Site.Exec.Replay.Chain
