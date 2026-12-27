import BranchPaths

/-! The left and right producers are the very same operation. They
    may change the heap or raise. Only a successful result licenses a
    taken edge. A failure uses the real handler rows at the saved PCs. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Jumps
open Site.Fallthrough (Change)

def mode := 134217728
def name := Catalog.branchName
def enabled (args : List String) := args.contains name

def selected (c : Change) := !c.left.isEmpty

def takenShape (c : Change) :=
  decide (c.left = [.ifTrue] ∧ c.right = [] ∨ c.right = [.ifTrue] ∧ c.left = [])

def offered (args : List String) (p : Pool) (c : Change) :=
  (if c.conversion then
    args.contains "string-conversion" && StringConversion.conversion p c.call
  else decide ((c.name,c.given) ∈ args.filterMap ReturnLaw.parse)) &&
    ReturnLaw.matchesCall p c.name c.call && decide (c.given = .truthy)

def retainedAt (c : Change) (x : Nat) : Op := ⟨c.call,x,none⟩

def checkCall (args : List String) (p : Pool) (a b : Body) (ma mb da db : List Nat) (r : Links)
    (x y u v : Nat) (c : Change) :=
  let l := retainedAt c x
  let k := retainedAt c y
  let first := nextPC l
  let second := nextPC k
  takenShape c && offered args p c && !ma.contains x && !mb.contains y &&
    decide (fetch a x = some l ∧ fetch b y = some k) &&
    rowCheck r (active a first) (active b second) && r u v &&
    [true,false].any fun keep =>
      arm a ma da first u (selected c) keep && arm b mb db second v (!selected c) keep

variable {H : Type} {a b : Image} {i x y u v : Nat} {host : Host H} {maps : Maps}
  {ma mb : Masks} {da db : List Nat} {init last : Process H} {l r : List (Saved H)} {s : State H} {log : History}
  {args : List String} {c : Change}

theorem call (connected : Connections a b maps)
    (ca : ControlsAt a host i) (cb : ControlsAt b host i)
    (qa : QuietAt a host ma init i da) (qb : QuietAt b host mb last i db)
    (rest : Pending maps l r)
    (before : Jumps.Reaches a host ma init (here i l x s log))
    (after : Jumps.Reaches b host mb last (here i r y s log))
    (valid : checkCall args a.pool (atIndex a i) (atIndex b i) (ma i) (mb i) da db
      (links (maps i)) x y u v c)
    (pre : Skip.need a.pool (host.vm i) c)
    (pass : Skip.permits (host.router.allow a.pool i) c) :
    Next a b host maps ma mb (here i l x s log) (here i r y s log) := by
  simp only [checkCall,offered,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.any_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨_,⟨⟨_,matchCall⟩,given⟩⟩,off⟩,other⟩,read,read'⟩,rows⟩,linked⟩,keep,_,old,new⟩ := valid
  have allow := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).1
  have also := allow
  rw [connected.pool] at also
  have fst := visibleStep (rest := l) (s := s) (log := log) (mask := ma) off read allow
  have snd := visibleStep (rest := r) (s := s) (log := log) (mask := mb) other read' also
  simp only [tick,read,read',retainedAt,service,← connected.pool] at fst snd
  cases go : (step a.pool (host.vm i) c.call s).2 with
  | stop e =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    simp only [walk,fst,snd,go]
    exact ⟨rest,.finish (rows_ok rows) _ _⟩
  | take k t =>
    have eq := Pred.first matchCall go
    subst k
    obtain ⟨w,tail,stk,top⟩ := pre s t go
    rw [given] at top
    simp only [go,action,Option.getD_none,beq_self_eq_true,if_true] at fst snd
    obtain ⟨n,ha⟩ := runArm ca qa (before.after fst) old stk (truth top)
    obtain ⟨m,hb⟩ := runArm cb qb (after.after snd) new stk (truth top)
    refine ⟨n+1,m+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
    simp only [here] at ha hb
    rw [walk,walk,fst,snd,ha,hb]
    exact ⟨rest,.pc linked⟩

end Site.Exec.Elision
