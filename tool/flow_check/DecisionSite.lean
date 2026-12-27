import DecisionLanding

/-! Check a finite table of paths. The input contract determines the
    rows, in a fixed order. The two sides may use different control
    instructions and still meet at a pair of linked continuations. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Stack Jumps Elision

def Path.finish (a b : Body) (ma mb : List Nat) (r : Links) (path : Path) (u v : Spot) :=
  match path.joint with
  | none => decide (u.stack = v.stack) && r u.pc v.pc
  | some q => decide (q.x = u.pc ∧ q.y = v.pc) &&
      q.guardAt a b ma mb r (u.stack.head?.map (fun x : Token => x.takes q.kind)) &&
      Joint.compatible q.kind u.stack v.stack

def Path.agrees (a b : Body) (ma mb : List Nat) (r : Links) (i j : Nat) (g : Input) (path : Path) :=
  (path.run a g true i).any fun u =>
    (path.run b g false j).any fun v =>
      path.finish a b ma mb r u v

def Path.check (args : List String) (p : Pool) (a b : Body) (ma mb da db : List Nat)
    (r : Links) (i j : Nat) (g : Input) (path : Path) :=
  (g.code != [] || (!path.left.isEmpty && !path.right.isEmpty)) &&
  (verified args p a ma da path.left [path.input] && verified args p b mb db path.right [path.input]) &&
  path.agrees a b ma mb r i j g

def check (args : List String) (p : Pool) (a b : Body) (ma mb da db : List Nat)
    (r : Links) (x y i j : Nat) (d : Cut) :=
  (d.gate.legal args p a && straight a (active a i) i x d.gate.code &&
    straight b (active b j) j y d.gate.code && rowCheck r (active a i) (active b j)) &&
  (decide (d.paths.map Path.input = d.gate.cases) &&
    (decide (d.gate ≠ .any) || (headOK a ma i d && headOK b mb j d))) &&
  d.paths.all (Path.check args p a b ma mb da db r i j d.gate)

variable {H : Type} {a b : Image} {f i j x y : Nat} {host : Host H} {maps : Maps}
  {s : State H} {log : History} {init last : Process H} {ma mb : Masks}
  {da db : List Nat} {l r : List (Saved H)} {args : List String} {d : Cut}

private theorem extend {u z : Process H} {n : Nat}
    (seen : Jumps.Reaches a host ma init u) (step : walk (projected a host ma) n u = z) :
    Jumps.Reaches a host ma init z := by
  obtain ⟨k,h⟩ := seen
  exact ⟨k+n,by rw [walk_add,h]; exact step⟩

private theorem follow_side {w : Value} {u : Spot} {path : Path} {side : Bool}
    (frame : Frame a host ma init f da)
    (before : Jumps.Reaches a host ma init (here f l i (put s w) log))
    (mem : path ∈ d.paths) (which : path.input = classify w)
    (ok : verified args a.pool (atIndex a f) (ma f) da (path.side side) [path.input])
    (pass : d.labelsOK (fun l => host.router.allow a.pool f l && Elision.visible l))
    (law : d.requires a.pool (host.vm f))
    (ha : Choice.LocalPath a host ma f l)
    (replay : Replays d.gate a.pool (host.vm f) s w log)
    (go : path.run (atIndex a f) d.gate side i = some u) :
    ∃ k, walk (projected a host ma) ((path.side side).length + k) (here f l i (put s w) log) =
      realize f l s w log u := by
  obtain ⟨spot,pathOK,endOK⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨k,rest⟩ := restore_side ha replay which
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2 endOK
  refine ⟨k,?_⟩
  rw [walk_add]
  have first : realize f l s w log ⟨i,[path.input]⟩ = here f l i (put s w) log := by
    simp [realize,which,build,restore]
  rw [← first] at before ⊢
  rw [follow_sound frame before ok (permissions pass mem) (promises law mem) pathOK]
  exact rest

private theorem nonempty {n m : Nat} {ls : List Label} {left right : List Cell}
    (one : ls ≠ [] → 0 < n) (two : ls ≠ [] → 0 < m)
    (progress : ls != [] || (!left.isEmpty && !right.isEmpty)) :
    0 < n + left.length ∧ 0 < m + right.length := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.ne_nil_iff_length_pos] at progress
  rcases progress with many | pair
  · have h := List.ne_nil_iff_length_pos.mpr many
    exact ⟨Nat.add_pos_left (one h) _,Nat.add_pos_left (two h) _⟩
  · exact ⟨Nat.add_pos_right _ pair.1,Nat.add_pos_right _ pair.2⟩

theorem sound (connected : Connections a b maps)
    (fa : Frame a host ma init f da) (fb : Frame b host mb last f db)
    (pending : Pending maps l r)
    (before : Jumps.Reaches a host ma init (here f l x s log))
    (after : Jumps.Reaches b host mb last (here f r y s log))
    (valid : check args a.pool (atIndex a f) (atIndex b f) (ma f) (mb f) da db
      (links (maps f)) x y i j d)
    (ha : Choice.LocalPath a host ma f l) (hb : Choice.LocalPath b host mb f r)
    (pre : d.Ready a.pool (host.vm f) s)
    (pass : d.labelsOK (fun op => host.router.allow a.pool f op && Elision.visible op)) :
    Next a b host maps ma mb (here f l x s log) (here f r y s log) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨legal,xs⟩,ys⟩,rows⟩,cover,empty⟩,all⟩ := valid
  have permitFirst := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1
  obtain ⟨n,hn,one⟩ := following a.pool (service host f) xs permitFirst s log
  obtain ⟨m,hm,two⟩ := following a.pool (service host f) ys permitFirst s log
  have lhs := one.embed ha
  rw [connected.pool] at two
  have rhs := two.embed hb
  rw [← connected.pool] at rhs
  change walk _ n (here f l x s log) = Process.mk f l
      (resume _ _ (along a.pool (host.vm f) _ _)) at lhs
  change walk _ m (here f r y s log) = Process.mk f r
      (resume _ _ (along a.pool (host.vm f) _ _)) at rhs
  cases done : along a.pool (host.vm f) d.gate.code (.live s log) with
  | stop out hist =>
    have has : d.gate.code ≠ [] := by
      intro h
      rw [h] at done
      contradiction
    refine ⟨n,m,hn has,hm has,?_⟩
    rw [lhs,rhs,done]
    exact ⟨pending,.finish (rows_ok rows) hist out⟩
  | live t hist =>
    rw [done] at lhs rhs
    change walk _ _ _ = here f l i t hist at lhs
    change walk _ _ _ = here f r j t hist at rhs
    have laws := pre.1.1
    rcases input legal laws.1 (Cut.read pre) pre.1.2.2 done with ⟨raw,none⟩ | ⟨w,tail,stk,kind,replay⟩
    · simp only [raw,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.and_eq_true] at empty
      refine ⟨n+1,m+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
      rw [walk_add,walk_add,lhs,rhs,walk,walk,walk,walk,empty_head (fa.controls f) pass laws empty.1 none]
      rw [connected.pool] at pass laws
      rw [empty_head (fb.controls f) pass laws empty.2 none]
      exact ⟨pending,.done⟩
    · rw [← cover] at kind
      obtain ⟨path,mem,which⟩ := List.mem_map.mp kind
      have checked := List.all_eq_true.mp all path mem
      simp only [Path.check,Path.agrees,Bool.and_eq_true,Option.any_eq_true] at checked
      obtain ⟨⟨progress,ax,by'⟩,⟨u,vx⟩,p,⟨v,vy⟩,q,eq⟩ := checked
      let base := {t with stack := tail}
      have z : t = put base w := by simp [base,put,← stk]
      rw [z] at lhs rhs
      obtain ⟨k,go⟩ := follow_side (side := true) fa (extend before lhs) mem which ax pass laws ha replay p
      rw [connected.pool] at pass laws by' replay
      obtain ⟨h,back⟩ := follow_side (side := false) fb (extend after rhs) mem which by' pass laws hb replay q
      obtain ⟨nz,mz⟩ := nonempty hn hm progress
      simp only [Path.side,if_true,Bool.false_eq_true,if_false] at go back
      unfold Path.finish at eq
      cases ending : path.joint with
      | none =>
        simp only [ending,Bool.and_eq_true,decide_eq_true_eq] at eq
        obtain ⟨rfl,link⟩ := eq
        refine ⟨n+(path.left.length+k),m+(path.right.length+h),by omega,by omega,?_⟩
        rw [walk_add _ n,walk_add _ m,lhs,rhs,go,back]
        exact ⟨pending,.pc link⟩
      | some joint =>
        simp only [ending,Bool.and_eq_true,decide_eq_true_eq] at eq
        obtain ⟨⟨⟨rfl,rfl⟩,ready⟩,same⟩ := eq
        cases vx <;> cases vy <;> simp [Joint.compatible] at same
        rename_i x xs y ys
        obtain ⟨cmp,rfl⟩ := same
        refine ⟨(n+(path.left.length+k))+1,(m+(path.right.length+h))+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
        rw [walk_add _ (n+(path.left.length+k)) 1,walk_add _ (m+(path.right.length+h)) 1,
          walk_add _ n,walk_add _ m,lhs,rhs,go,back]
        simp only [walk,realize,build]
        apply Joint.take (fa.controls f) (fb.controls f) pending ready
        · simp only [test_semantics,cmp]
        · exact .inr (by simp [test_semantics])

end Site.Exec.Decision
