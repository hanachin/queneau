import HoistPaths

/-! Replay both sides. The induction keeps an arbitrary value hidden
    on one side, an identical temporary stack on both, and a proof
    that reading now would still yield that value. The continuations
    can be shared with any other part of the whole-body proof. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack Jumps Elision Hidden

variable {H : Type} {a b : Image} {f x y : Nat} {host : Host H} {maps : Maps}
  {s : State H} {log : History} {init last : Process H} {ma mb : Masks}
  {da db : List Nat} {l r : List (Saved H)} {args : List String}
  {q : Read} {w : Value} {base : List Value}

private theorem tree_sound (connected : Connections a b maps)
    (fa : Decision.Frame a host ma init f da) (fb : Decision.Frame b host mb last f db)
    (pending : Pending maps l r) (ha : Choice.LocalPath a host ma f l) (hb : Choice.LocalPath b host mb f r)
    (facts : Operands.Primitives a.pool (host.vm f))
    (late : (q.key.code 0).all (Permit host a.pool f)) (tree : Tree)
    (checked : tree.valid (atIndex a f) (atIndex b f) (ma f) (mb f) da db (links (maps f)) q s.stack.length)
    (rules : tree.Rules a.pool (host.vm f) q.key)
    (pass : tree.labels.all (Permit host a.pool f))
    (holds : q.key.Has a.pool (host.vm f) s w)
    (before : Jumps.Reaches a host ma init (here f l tree.x (save s (q.tail true w base)) log))
    (after : Jumps.Reaches b host mb last (here f r tree.y (save s (q.tail false w base)) log)) :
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
    simp only [Tree.x,Tree.y] at before after ⊢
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
      obtain ⟨n',m',_,endOK⟩ := ih valid laws pass.2.2 next (onward before one) (onward after two)
      refine ⟨n+n',m+m',fun _ => ⟨Nat.add_pos_left positive.1 _,Nat.add_pos_left positive.2 _⟩,?_⟩
      rw [walk_add,walk_add,one,two]
      exact endOK
  | split i j kind fall taken no yes =>
    simp only [Tree.valid,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨pos,xs⟩,ys⟩,fallOK⟩,takeOK⟩ := checked
    simp only [Tree.labels,List.all_append,Bool.and_eq_true] at pass
    simp only [Tree.x,Tree.y] at before after ⊢
    have rules1 : fall.Rules a.pool (host.vm f) q.key :=
      fun op mem => rules op (List.mem_append_left _ mem)
    have rules2 : taken.Rules a.pool (host.vm f) q.key :=
      fun op mem => rules op (List.mem_append_right _ mem)
    cases st : s.stack with
    | nil => simp [st] at pos
    | cons v vs =>
      have one := choose fa before xs st
      have two := choose fb after ys st
      have alive := onward before (n := 1) (by exact one)
      have active := onward after (n := 1) (by exact two)
      simp only [st,List.length_cons,Nat.add_sub_cancel] at fallOK takeOK
      cases h : branch kind.name v with
      | false =>
        simp only [h,Bool.false_eq_true,if_false] at one two alive active
        obtain ⟨n,m,_,endOK⟩ := no fallOK rules1 pass.1 (holds.stack vs) alive active
        refine ⟨n+1,m+1,fun _ => ⟨Nat.succ_pos _,Nat.succ_pos _⟩,?_⟩
        rw [walk,walk,one,two]
        exact endOK
      | true =>
        simp only [h,if_true] at one two alive active
        obtain ⟨n,m,_,endOK⟩ := yes takeOK rules2 pass.2 (holds.stack vs) alive active
        refine ⟨n+1,m+1,fun _ => ⟨Nat.succ_pos _,Nat.succ_pos _⟩,?_⟩
        rw [walk,walk,one,two]
        exact endOK

theorem sound {c : Cut} (connected : Connections a b maps)
    (fa : Decision.Frame a host ma init f da) (fb : Decision.Frame b host mb last f db)
    (pending : Pending maps l r)
    (before : Jumps.Reaches a host ma init (here f l x s log))
    (after : Jumps.Reaches b host mb last (here f r y s log))
    (ok : check args a.pool (atIndex a f) (atIndex b f) (ma f) (mb f) da db
      (links (maps f)) x y c)
    (ha : Choice.LocalPath a host ma f l) (hb : Choice.LocalPath b host mb f r)
    (pre : c.Ready a.pool (host.vm f) s) (pass : c.labels.all (Permit host a.pool f)) :
    Next a b host maps ma mb (here f l x s log) (here f r y s log) := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,progress⟩,xs⟩,ys⟩,valid⟩ := ok
  simp only [Cut.labels,List.all_append,Bool.and_eq_true] at pass
  obtain ⟨⟨facts,rules⟩,w,held⟩ := pre
  have start := held.stack []
  obtain ⟨i,one⟩ := enter (base := s.stack) (log := log) rfl ha xs pass.1.1 start rfl
  obtain ⟨j,two⟩ := enter (base := s.stack) (log := log) connected.pool hb ys pass.1.1 start rfl
  obtain ⟨n,m,pos,endOK⟩ := tree_sound (s := {s with stack := []}) (log := log) (base := s.stack) connected fa fb pending ha hb facts pass.1.2 c.tree
    valid rules pass.2 start (onward before one) (onward after two)
  refine ⟨i+n,j+m,Nat.add_pos_right _ (pos progress).1,Nat.add_pos_right _ (pos progress).2,?_⟩
  rw [walk_add,walk_add]
  change Together maps (walk _ n (walk _ i (here f l x (save {s with stack := []} s.stack) log)))
    (walk _ m (walk _ j (here f r y (save {s with stack := []} s.stack) log)))
  rw [one,two]
  exact endOK

end Site.Exec.Hoist
