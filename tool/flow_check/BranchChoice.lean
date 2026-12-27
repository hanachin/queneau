import BranchFork

/-! A two-way short circuit. Evaluate the common expression once.
    A false test takes the fallback with the original lower stack.
    On success only the old program needs to reconstruct the value.
    It can then share a tail, or already be at the corresponding PC. -/
namespace Site.Exec.Elision.Choice
open Flow Flow.Machine Stack Jumps

def exitOK (a : Body) (b : Body) (ma db : List Nat) (r : Links)
    (j k u dst : Nat) :=
  if k == u then db.contains (j+1) && r k dst
  else u == k+2 && ma.contains k &&
    rowCheck r (active a (k+2)) (active b (j+1+2)) &&
      (fetch a k).any fun op =>
        decide (op.label = plain "jump" ∧ op.pc = k) && op.dest.any (r · dst)

def shape (a b : Body) (ma mb da db : List Nat) (r : Links) (i j k u v : Nat) :=
  (ma.contains i && da.contains i) &&
    (!mb.contains j && mb.contains (j+1) && !mb.contains (j+3)) &&
    (decide (fetch b j = some ⟨plain "dup",j,none⟩) &&
     decide (fetch b (j+3) = some ⟨plain "pop",j+3,none⟩) && v == j+4) &&
    (Pred.target a i .ifFalse).any fun old =>
      (Pred.target b (j+1) .ifTrue).any fun dst => r old v && exitOK a b ma db r j k u dst

def check (args : List String) (p : Pool) (a b : Body) (ma mb da db : List Nat) (r : Links)
    (x y i j k u v : Nat) (q : Reads.Receiver) :=
  (Repeat.required args p a q).isSome &&
  (straight a (active a i) i x (Repeat.first q) &&
   straight b (active b j) j y (Repeat.first q) &&
   rowCheck r (active a i) (active b j)) &&
  straight a (active a k) k (i+2) (Repeat.again q) && shape a b ma mb da db r i j k u v

variable {H : Type} {a b : Image} {f x y i j k u v : Nat} {host : Host H} {maps : Maps}
  {s : State H} {log : History} {init last : Process H} {ma mb : Masks}
  {da db : List Nat} {l r : List (Saved H)} {args : List String} {q : Reads.Receiver}

def TogetherLater (a b : Image) (host : Host H) (maps : Maps) (ma mb : Masks) (x y : Process H) :=
  ∃ n m, Together maps (walk (projected a host ma) n x) (walk (projected b host mb) m y)

abbrev LocalPath (a : Image) (host : Host H) (mark : Masks) (f : Nat) (rest : List (Saved H)) :=
  Embeds a.pool (service host f) (atIndex a f)
    (fun l => host.router.allow a.pool f l && visible l)
    (projected a host mark) (Process.mk f rest)

private theorem finishTrue {w : Value} {dst : Nat}
    (ca : ControlsAt a host f) (cb : ControlsAt b host f)
    (qb : QuietAt b host mb last f db)
    (pending : Pending maps l r)
    (seen : Jumps.Reaches b host mb last (here f r (j+1) (put (put s w) w) log))
    (ok : exitOK (atIndex a f) (atIndex b f) (ma f) db (links (maps f)) j k u dst)
    (marked : (mb f).contains (j+1))
    (read : fetch (atIndex b f) (j+1) = some ⟨plain "branchif",j+1,some dst⟩)
    (yes : w.truth) :
    TogetherLater a b host maps ma mb (here f l k (put s w) log)
      (here f r (j+1) (put (put s w) w) log) := by
  unfold exitOK at ok
  split at ok
  · obtain ⟨solo,next⟩ := Bool.and_eq_true_iff.mp ok
    have go := (taken (tail := (put s w).stack) cb qb seen marked solo read rfl yes).1
    refine ⟨0,1,?_⟩
    rw [walk,walk,go]
    exact ⟨pending,.pc next⟩
  · simp only [Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,jump⟩,rows⟩,⟨label,pos,target⟩,readJump,⟨rfl,rfl⟩,out,h,next⟩ := ok
    cases h
    exact ⟨1,1,togetherPoll ca cb pending jump marked readJump read (rows_ok rows) next yes⟩


private theorem atTest {w : Value}
    (ca : ControlsAt a host f) (cb : ControlsAt b host f)
    (qa : QuietAt a host ma init f da) (qb : QuietAt b host mb last f db)
    (pending : Pending maps l r)
    (before : Jumps.Reaches a host ma init (here f l i (put s w) log))
    (after : Jumps.Reaches b host mb last (here f r j (put s w) log))
    (ok : shape (atIndex a f) (atIndex b f) (ma f) (mb f) da db (links (maps f)) i j k u v)
    (redo : w.truth → ∃ n, walk (projected a host ma) n (here f l (i+2) s log) =
      here f l k (put s w) log) :
    TogetherLater a b host maps ma mb (here f l i (put s w) log) (here f r j (put s w) log) := by
  simp only [shape,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨lhs,solo⟩,⟨⟨start,rhs⟩,stop⟩⟩,⟨⟨copy,remove⟩,rfl⟩⟩,src,aRead,dst,bRead,fallback,exit⟩ := ok
  have load : projected b host mb (here f r j (put s w) log) =
      here f r (j+1) (put (put s w) w) log :=
    dup (v := w) (tail := s.stack) cb start copy rfl
  have old := Pred.located aRead
  have repl := Pred.located bRead
  cases h : w.truth with
  | false =>
    have first := takeUnless ca qa before lhs solo old h
    have fall : projected b host mb (here f r (j+1) (put (put s w) w) log) =
        here f r (j+3) (put s w) log := fallIf cb rhs repl h
    have discard : projected b host mb (here f r (j+3) (put s w) log) =
        here f r (j+4) s log := pop (v := w) (s := put s w) (tail := s.stack) cb stop remove rfl
    refine ⟨1,3,?_⟩
    simp only [walk,first,load,fall,discard]
    exact ⟨pending,.pc fallback⟩
  | true =>
    have first : projected a host ma (here f l i (put s w) log) =
        here f l (i+2) s log := fallUnless ca lhs old h
    obtain ⟨n,back⟩ := redo h
    obtain ⟨a',b',eq⟩ := finishTrue ca cb qb pending (after.after load) exit rhs repl h
    refine ⟨n+a'+1,b'+1,?_⟩
    rw [walk,first,walk_add,back,walk,load]
    exact eq


theorem sound (connected : Connections a b maps)
    (ca : ControlsAt a host f) (cb : ControlsAt b host f)
    (qa : QuietAt a host ma init f da) (qb : QuietAt b host mb last f db)
    (pending : Pending maps l r)
    (before : Jumps.Reaches a host ma init (here f l x s log))
    (after : Jumps.Reaches b host mb last (here f r y s log))
    (valid : check args a.pool (atIndex a f) (atIndex b f) (ma f) (mb f) da db
      (links (maps f)) x y i j k u v q)
    (ha : LocalPath a host ma f l) (hb : LocalPath b host mb f r)
    (pre : Repeat.Same a.pool (host.vm f) s log q)
    (pass : localOnly (fun op => host.router.allow a.pool f op && visible op) (.pick q i j k u v)) :
    Next a b host maps ma mb (here f l x s log) (here f r y s log) := by
  simp only [check,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨_,⟨⟨xs,ys⟩,rows⟩⟩,again⟩,ok⟩ := valid
  obtain ⟨allow,repeatOK⟩ := Bool.and_eq_true_iff.mp pass
  have nonempty : Repeat.first q ≠ [] := by simp [Repeat.first]
  obtain ⟨n,hn,one⟩ := following a.pool (service host f) xs allow s log
  obtain ⟨m,hm,two⟩ := following a.pool (service host f) ys allow s log
  have lhs := one.embed ha
  rw [connected.pool] at two
  have rhs := two.embed hb
  rw [← connected.pool] at rhs
  change walk _ n (here f l x s log) = Process.mk f l
      (resume _ _ (along a.pool (host.vm f) _ _)) at lhs
  change walk _ m (here f r y s log) = Process.mk f r
      (resume _ _ (along a.pool (host.vm f) _ _)) at rhs
  cases done : along a.pool (host.vm f) (Repeat.first q) (.live s log) with
  | stop out hist =>
    refine ⟨n,m,hn nonempty,hm nonempty,?_⟩
    rw [lhs,rhs,done]
    exact ⟨pending,.finish (rows_ok rows) hist out⟩
  | live t hist =>
    obtain ⟨state,w,rfl,replay⟩ := pre _ _ done
    rw [done] at lhs rhs
    have redo (yes : w.truth) : ∃ n, walk (projected a host ma) n (here f l (i+2) state hist) =
        here f l k (put state w) hist := by
      obtain ⟨u,_,path⟩ := following a.pool (service host f) again repeatOK state hist
      have back := path.embed ha
      change walk _ u (here f l (i+2) state hist) = Process.mk f l
        (resume _ _ (along a.pool (host.vm f) _ _)) at back
      rw [replay yes] at back
      exact ⟨u,back⟩
    have preA : Jumps.Reaches a host ma init (here f l i (put state w) hist) := by
      obtain ⟨i',hit⟩ := before
      exact ⟨i'+n,by rw [walk_add,hit]; exact lhs⟩
    have preB : Jumps.Reaches b host mb last (here f r j (put state w) hist) := by
      obtain ⟨j',hit⟩ := after
      exact ⟨j'+m,by rw [walk_add,hit]; exact rhs⟩
    obtain ⟨a',b',eq⟩ := atTest ca cb qa qb pending preA preB ok redo
    refine ⟨n+a',m+b',Nat.add_pos_left (hn nonempty) _,Nat.add_pos_left (hm nonempty) _,?_⟩
    rw [walk_add,walk_add,lhs,rhs]
    exact eq

end Site.Exec.Elision.Choice
