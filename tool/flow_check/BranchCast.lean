import BranchChoice

/-! Check the values actually materialized by a pair of branches.
    A positive cast needs an exact boolean result. In the inverse
    direction ordinary ! works for every Ruby value, including nil.
    A common producer can stop early, with the same effects and rows. -/
namespace Site.Exec.Elision.Materialize
open Flow Flow.Machine Stack Jumps Answer

def exitOK (args : List String) (a : Body) (ma da : List Nat) (r : Links)
    (c : Cast) (v : Nat) :=
  if c.join then
    Jumps.enabled args && ma.contains c.afterTrue && da.contains c.afterTrue &&
      ((fetch a c.afterTrue).bind (forward a c.afterTrue)).any (r · v)
  else r c.afterTrue v

def arms (args : List String) (p : Pool) (a : Body) (ma da : List Nat) (r : Links)
    (c : Cast) (u v : Nat) :=
  (ma.contains c.test && da.contains c.test &&
    decide (fetch a c.test = some ⟨plain "branchunless",c.test,some c.otherwise⟩)) &&
  (u == c.afterFalse && c.otherwise == c.afterTrue + (if c.join then 2 else 1)) &&
  (straight a (active a c.afterTrue) c.afterTrue (c.test+2) [c.positive] &&
    straight a (active a u) u c.otherwise [c.negative]) &&
  decide (Methods.constant p c.positive = some (.bool (!c.invert)) ∧
    Methods.constant p c.negative = some (.bool c.invert)) &&
  (r u v && exitOK args a ma da r c v)

def check (args : List String) (p : Pool) (a b : Body) (ma da : List Nat) (r : Links)
    (x y u v : Nat) (c : Cast) :=
  (c.rule.allowed args p &&
    straight a (active a c.test) c.test x c.code &&
    straight b (active b v) v y c.replacement &&
    rowCheck r (active a c.test) (active b v)) &&
  arms args p a ma da r c u v

variable {H : Type} {a b : Image} {f x y u v : Nat} {host : Host H} {maps : Maps}
  {s : State H} {log : History} {init : Process H} {ma mb : Masks}
  {da : List Nat} {l r : List (Saved H)} {args : List String} {c : Cast}

def QuietJump (a : Image) (host : Host H) (mask : Masks) (init : Process H) (i : Nat) (due : List Nat) :=
  ∀ {pc rest s log}, Jumps.Reaches a host mask init (here i rest pc s log) →
    due.contains pc → ¬ isTest (atIndex a i) pc → (host.vm i).interrupt s = .ok s

private theorem more {w z : Process H} {n : Nat} (seen : Jumps.Reaches a host ma init w)
    (step : walk (projected a host ma) n w = z) : Jumps.Reaches a host ma init z := by
  obtain ⟨i,h⟩ := seen
  exact ⟨i+n,by rw [walk_add,h]; exact step⟩

private theorem load {pc k : Nat} {op : Label} {w : Value}
    (ha : Choice.LocalPath a host ma f l)
    (code : straight (atIndex a f) (active (atIndex a f) k) k pc [op])
    (pass : host.router.allow a.pool f op && visible op)
    (val : Methods.constant a.pool op = some w) :
    ∃ n, walk (projected a host ma) n (here f l pc s log) = here f l k (put s w) log := by
  obtain ⟨n,_,path⟩ := following a.pool (service host f)
      (allow := fun k => host.router.allow a.pool f k && visible k) code (by simpa using pass) s log
  have go := path.embed ha
  change walk _ n (here f l pc s log) = Process.mk f l
    (resume _ _ (scalar a.pool (host.vm f) op (.live s log))) at go
  rw [Replay.inert val] at go
  exact ⟨n,go⟩

private theorem finishTrue (ca : Controls a host) (idle : QuietJump a host ma init f da)
    (seen : Jumps.Reaches a host ma init (here f l c.afterTrue s log))
    (ok : exitOK args (atIndex a f) (ma f) da (links (maps f)) c v) :
    ∃ k n, links (maps f) k v ∧
      walk (projected a host ma) n (here f l c.afterTrue s log) = here f l k s log := by
  unfold exitOK at ok
  split at ok
  · simp only [Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨⟨_,mark⟩,solo⟩,dst,⟨op,read,jump⟩,next⟩ := ok
    have no : ¬ isTest (atIndex a f) c.afterTrue := by
      simp [isTest,read,(forward_ok jump).2.1,tests,plain]
    exact ⟨dst,1,next,(Jumps.skip ca mark read jump (idle seen solo no) l log).1⟩
  · exact ⟨_,0,ok,rfl⟩

def value (c : Cast) (w : Value) := Value.bool (if w.truth then !c.invert else c.invert)

private theorem atTest {w : Value}
    (ca : ∀ i, ControlsAt a host i) (qa : QuietAt a host ma init f da)
    (idle : QuietJump a host ma init f da)
    (seen : Jumps.Reaches a host ma init (here f l c.test (put s w) log))
    (ha : Choice.LocalPath a host ma f l)
    (pos : host.router.allow a.pool f c.positive && visible c.positive)
    (neg : host.router.allow a.pool f c.negative && visible c.negative)
    (ok : arms args a.pool (atIndex a f) (ma f) da (links (maps f)) c u v) :
    ∃ k n, 0 < n ∧ links (maps f) k v ∧ walk (projected a host ma) n
      (here f l c.test (put s w) log) = here f l k (put s (value c w)) log := by
  simp only [arms,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨mark,solo⟩,read⟩,_⟩,go,back⟩,yes,no⟩,link,exit⟩ := ok
  cases h : w.truth with
  | false =>
    have first := takeUnless (ca f) qa seen mark solo read h
    obtain ⟨n,last⟩ := load (s := s) (log := log) ha back neg no
    exact ⟨_,n+1,Nat.succ_pos _,link,by rw [walk,first,last]; simp [value,h]⟩
  | true =>
    have first : projected a host ma (here f l c.test (put s w) log) =
        here f l (c.test+2) s log := fallUnless (ca f) mark read h
    obtain ⟨n,last⟩ := load (s := s) (log := log) ha go pos yes
    have control : Controls a host := fun i label valid => ca i label (Bool.or_eq_true_iff.mpr (.inl valid))
    obtain ⟨k,m,hit,rest⟩ := finishTrue control idle (more (seen.after first) last) exit
    exact ⟨k,n+m+1,Nat.succ_pos _,hit,by rw [walk,first,walk_add,last,rest]; simp [value,h]⟩

private theorem inverse {pc dst : Nat} (ca : ControlsAt a host f)
    (read : fetch (atIndex a f) pc = some ⟨plain "branchunless",pc,some dst⟩)
    (mark : (ma f).contains pc) (empty : s.stack = []) :
    projected a host ma (here f l pc s log) = ⟨f,l,⟨.done .invalid,log⟩⟩ := by
  have pass := ca (plain "branchunless") (by decide)
  unfold plain at pass
  simp only [projected,omitted,here,mark,relog,Stack.advance,read,plain,pass,if_true,
    tick,service,step,Machine.advance,empty,action,finish]
  rfl

theorem sound (connected : Connections a b maps)
    (ca : ∀ i, ControlsAt a host i) (qa : QuietAt a host ma init f da)
    (idle : QuietJump a host ma init f da)
    (pending : Pending maps l r)
    (before : Jumps.Reaches a host ma init (here f l x s log))
    (valid : check args a.pool (atIndex a f) (atIndex b f) (ma f) da
      (links (maps f)) x y u v c)
    (ha : Choice.LocalPath a host ma f l) (hb : Choice.LocalPath b host mb f r)
    (pre : Answer.Returns a.pool (host.vm f) c.rule)
    (pass : localOnly (fun op => host.router.allow a.pool f op && visible op) (.cast c u v)) :
    Next a b host maps ma mb (here f l x s log) (here f r y s log) := by
  simp only [check,Source.allowed,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨_,auth⟩,xs⟩,ys⟩,rows⟩,arm⟩ := valid
  obtain ⟨common,neg⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨allow,pos⟩ := Bool.and_eq_true_iff.mp common
  obtain ⟨m,hm,two⟩ := following a.pool (service host f) ys allow s log
  rw [connected.pool] at two
  have rhs := two.embed hb
  rw [← connected.pool] at rhs
  change walk _ m (here f r y s log) = Process.mk f r
      (resume _ _ (along a.pool (host.vm f) c.rule.code _)) at rhs
  have positive := hm c.rule.nonempty
  cases src : c.source with
  | some op =>
    have rule : c.rule = op := by simp [Cast.rule,src]
    have code : c.code = op.code := by simp [Cast.code,src]
    rw [code] at xs
    unfold Cast.replacement at allow
    rw [rule] at allow
    obtain ⟨n,hn,one⟩ := following a.pool (service host f) xs allow s log
    have lhs := one.embed ha
    change walk _ n (here f l x s log) = Process.mk f l
      (resume _ _ (along a.pool (host.vm f) op.code _)) at lhs
    rw [rule] at rhs auth pre
    cases done : along a.pool (host.vm f) op.code (.live s log) with
    | stop out hist =>
      refine ⟨n,m,?_,positive,?_⟩
      · exact hn op.nonempty
      · rw [lhs,rhs,done]
        exact ⟨pending,.finish (rows_ok rows) hist out⟩
    | live t hist =>
      obtain ⟨flag,tail,eq⟩ := Answer.exact auth pre done
      let base := {t with stack := tail}
      have z : t = put base (.bool flag) := by simp [put,base,← eq]
      rw [done,z] at lhs rhs
      have seen : Jumps.Reaches a host ma init (here f l c.test (put base (.bool flag)) hist) :=
        more before lhs
      obtain ⟨k,m',nz,next,last⟩ := atTest ca qa idle seen ha pos neg arm
      have unchanged : value c (.bool flag) = .bool flag := by
        cases flag <;> simp [value,Cast.invert,src,Value.truth]
      rw [unchanged] at last
      refine ⟨n+m',m,Nat.add_pos_right _ nz,positive,?_⟩
      rw [walk_add,lhs,rhs]
      change Together maps (walk _ m' (here f l c.test (put base (.bool flag)) hist)) _
      rw [last]
      exact ⟨pending,.pc next⟩
  | none =>
    have rule : c.rule = .operator .negate := by simp [Cast.rule,src]
    have old : x = c.test := by simpa [Cast.code,src,straight] using xs
    subst x
    rw [rule] at pre rhs
    have contract : Pred.Rules a.pool (host.vm f) [.negate] := by
      intro op h
      rw [List.mem_singleton.mp h]
      exact pre
    have eq := Pred.evaluated contract s log
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
    rw [Source.code,eq] at rhs
    cases stack : s.stack with
    | nil =>
      simp only [arms,Bool.and_eq_true,decide_eq_true_eq] at arm
      obtain ⟨⟨⟨⟨⟨⟨mark,_⟩,read⟩,_⟩,_⟩,_⟩,_⟩ := arm
      refine ⟨1,m,Nat.one_pos,positive,?_⟩
      simp only [Pred.exit,stack,List.isEmpty_cons,Bool.false_eq_true,if_false] at rhs
      rw [walk,walk,inverse (ca f) read mark stack,rhs]
      exact ⟨pending,.done⟩
    | cons w tail =>
      let base := {s with stack := tail}
      have z : s = put base w := by simp [put,base,← stack]
      have seen : Jumps.Reaches a host ma init (here f l c.test (put base w) log) := by
        rw [← z]; exact before
      obtain ⟨k,n,nz,next,last⟩ := atTest ca qa idle seen ha pos neg arm
      have converted : Pred.exit [.negate] s log = .live (put base (value c w)) log := by
        cases h : w.truth <;>
          simp [Pred.exit,stack,Predicate.apply,Predicate.Unary.test,h,put,base,value,Cast.invert,src]
      rw [converted] at rhs
      refine ⟨n,m,nz,positive,?_⟩
      rw [rhs]
      have path : walk (projected a host ma) n (here f l c.test s log) =
          here f l k (put base (value c w)) log :=
        (congrArg (fun t => walk (projected a host ma) n (here f l c.test t log)) z).trans last
      rw [path]
      exact ⟨pending,.pc next⟩

end Site.Exec.Elision.Materialize
