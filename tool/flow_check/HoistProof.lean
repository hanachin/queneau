import HoistPaths

/-! Replay both sides. The induction keeps an arbitrary value hidden
    on one side, an identical temporary stack on both, and a proof
    that reading now would still yield that value. The continuations
    can be shared with any other part of the whole-body proof. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack Jumps Elision Hidden

variable {H : Type} {a b : Image} {f x y : Nat} {host : Host H} {maps : Maps}
  {s : State H} {log : History} {ma mb : Masks}
  {l r : List (Saved H)} {args : List String}
  {q : Read} {w : List Value} {base : List Value}

private theorem tree_sound (connected : Connections a b maps)
    (fa : ControlsAt a host f) (fb : ControlsAt b host f)
    (pending : Pending maps l r) (ha : Choice.LocalPath a host ma f l) (hb : Choice.LocalPath b host mb f r)
    (facts : Operands.Primitives a.pool (host.vm f)) (polls : Checkpoints a.pool (host.vm f) q.key)
    (late : (q.key.code 0).all (Permit host a.pool f)) (tree : Tree)
    (checked : tree.valid (atIndex a f) (atIndex b f) (ma f) (mb f) (links (maps f)) q s.stack.length)
    (rules : tree.Rules a.pool (host.vm f) q.key)
    (pass : tree.labels.all (Permit host a.pool f))
    (holds : q.key.Has a.pool (host.vm f) s w) :
    ∃ n m, ((tree.polls true) ≠ [] → 0 < n ∧ 0 < m) ∧ Together maps
      (walk (projected a host ma) n (here f l tree.x (save s (q.tail true w base)) log))
      (walk (projected b host mb) m (here f r tree.y (save s (q.tail false w base)) log)) := by
  induction tree generalizing s log with
  | stop i j =>
    simp only [Tree.valid,Read.exit,Bool.and_eq_true,beq_iff_eq,List.length_eq_zero_iff] at checked
    obtain ⟨⟨⟨empty,xs⟩,ys⟩,link⟩ := checked
    obtain ⟨n,one⟩ := exitPath (base := base) (log := log) rfl ha xs late holds empty
    obtain ⟨m,two⟩ := exitPath (base := base) (log := log) connected.pool hb ys late holds empty
    refine ⟨n,m,by simp [Tree.polls],?_⟩
    simp only [Tree.x,Tree.y,one,two]
    exact ⟨pending,.pc link⟩
  | step i j u v more ih =>
    simp only [Tree.valid,Bool.and_eq_true,Option.any_eq_true] at checked
    obtain ⟨⟨⟨⟨twins,xs⟩,ys⟩,rows⟩,k,shape,valid⟩ := checked
    simp only [Tree.labels,List.all_cons,Bool.and_eq_true] at pass
    obtain ⟨n,pos,one⟩ := run rfl ha xs (by simpa using pass.1) (save s (q.tail true w base)) log
    obtain ⟨m,pos',two⟩ := run connected.pool hb ys (by simpa using pass.2.1)
      (save s (q.tail false w base)) log
    have positive := And.intro (pos (by simp)) (pos' (by simp))
    have law := rules u List.mem_cons_self
    obtain ⟨frame,preserve⟩ := framed (log := log) facts law.1 law.2 holds shape
    simp only [along,List.foldl_cons,List.foldl_nil] at one two
    rw [paired twins] at two
    rw [frame] at one two
    simp only [Tree.x,Tree.y]
    cases done : scalar a.pool (host.vm f) u (.live s log) with
    | stop out hist =>
      refine ⟨n,m,fun _ => positive,?_⟩
      rw [one,two,done]
      exact ⟨pending,.finish (rows_ok rows) hist out⟩
    | live t hist =>
      simp only [done,Hidden.extend,resume] at one two
      obtain ⟨len,next⟩ := preserve t hist done
      have laws : more.Rules a.pool (host.vm f) q.key :=
        fun z mem => rules z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
      rw [← len] at valid
      obtain ⟨n',m',_,endOK⟩ := ih (s := t) (log := hist) valid laws pass.2.2 next
      refine ⟨n+n',m+m',fun _ => ⟨Nat.add_pos_left positive.1 _,Nat.add_pos_left positive.2 _⟩,?_⟩
      rw [walk_add,walk_add,one,two]
      exact endOK
  | split i j kind fall taken no yes =>
    simp only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨pos,xs⟩,ys⟩,rows⟩,fallOK⟩,takeOK⟩ := checked
    simp only [Tree.labels,List.all_append,Bool.and_eq_true] at pass
    simp only [Tree.x,Tree.y]
    have rules1 : fall.Rules a.pool (host.vm f) q.key :=
      fun op mem => rules op (List.mem_append_left _ mem)
    have rules2 : taken.Rules a.pool (host.vm f) q.key :=
      fun op mem => rules op (List.mem_append_right _ mem)
    cases st : s.stack with
    | nil => simp [st] at pos
    | cons v vs =>
      have one := choose (ma := ma) (log := log) (l := l) (base := q.tail true w base) fa polls xs st
      have two := choose (ma := mb) (log := log) (l := r) (base := q.tail false w base) fb polls ys st
      simp only [st,List.length_cons,Nat.add_sub_cancel] at fallOK takeOK
      cases h : branch kind.name v with
      | false =>
        simp only [h,Bool.false_eq_true,if_false] at one two
        obtain ⟨n,m,_,endOK⟩ := no (log := log) (s := {s with stack := vs}) fallOK rules1 pass.1 (holds.stack vs)
        refine ⟨n+1,m+1,fun _ => ⟨Nat.succ_pos _,Nat.succ_pos _⟩,?_⟩
        rw [walk,walk,one,two]
        exact endOK
      | true =>
        cases poll : (host.vm f).interrupt {s with stack := vs} with
        | error out =>
          simp only [h,if_true,poll] at one two
          refine ⟨1,1,fun _ => ⟨Nat.one_pos,Nat.one_pos⟩,?_⟩
          simp only [walk,one,two]
          exact ⟨pending,.finish (rows_ok rows) log out⟩
        | ok t =>
          simp only [h,if_true,poll] at one two
          obtain ⟨same,stable⟩ := polls.normal _ _ poll
          change t.stack = vs at same
          rw [← same] at takeOK
          have current : q.key.Has a.pool (host.vm f) t w := Values.map (holds.stack vs) stable
          obtain ⟨n,m,_,endOK⟩ := yes (s := t) (log := log) takeOK rules2 pass.2 current
          refine ⟨n+1,m+1,fun _ => ⟨Nat.succ_pos _,Nat.succ_pos _⟩,?_⟩
          rw [walk,walk,one,two]
          exact endOK

theorem sound {c : Cut} (connected : Connections a b maps)
    (fa : ControlsAt a host f) (fb : ControlsAt b host f)
    (pending : Pending maps l r)
    (ok : check args a.pool (atIndex a f) (atIndex b f) (ma f) (mb f)
      (links (maps f)) x y c)
    (ha : Choice.LocalPath a host ma f l) (hb : Choice.LocalPath b host mb f r)
    (pre : c.Ready a.pool (host.vm f) s) (pass : c.labels.all (Permit host a.pool f)) :
    Next a b host maps ma mb (here f l x s log) (here f r y s log) := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,progress⟩,xs⟩,ys⟩,valid⟩ := ok
  simp only [Cut.labels,List.all_append,Bool.and_eq_true] at pass
  obtain ⟨⟨facts,polls,rules⟩,w,held⟩ := pre
  have start := held.stack []
  obtain ⟨i,one⟩ := enter (base := s.stack) (log := log) rfl ha xs pass.1.1 start rfl
  obtain ⟨j,two⟩ := enter (base := s.stack) (log := log) connected.pool hb ys pass.1.1 start rfl
  obtain ⟨n,m,pos,endOK⟩ := tree_sound (s := {s with stack := []}) (log := log) (base := s.stack) connected fa fb pending ha hb facts polls pass.1.2 c.tree
    valid rules pass.2 start
  refine ⟨i+n,j+m,Nat.add_pos_right _ (pos progress).1,Nat.add_pos_right _ (pos progress).2,?_⟩
  rw [walk_add,walk_add]
  change Together maps (walk _ n (walk _ i (here f l x (save {s with stack := []} s.stack) log)))
    (walk _ m (walk _ j (here f r y (save {s with stack := []} s.stack) log)))
  rw [one,two]
  exact endOK

end Site.Exec.Hoist
