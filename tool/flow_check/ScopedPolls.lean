import Composed

/-! A numeric site can depend on a reaching store or one scoped
    argument while a *different* method uses conditional poll
    projection. Recompute the masks and the actual quiet obligations
    without the search hints. Neither set may change. -/
namespace Site.Exec.Stack.ScopedPolls
open Flow Flow.Machine Origin
open NumberAdmission (ordinary covered Justified Inputs)
open Jumps (Masks VisibleAgreement)

def requested (m : Nat) (args : List String) :=
  m == 4096 && Elision.enabled args && args.contains "numeric-predicates"

def plans (args : List String) (a b : Image) := Elision.maps 4096 (NumberAdmission.search args a b) a b

-- A mask determines which log entries are projected. A due site is a
-- marked conditional whose taken arm needs an interrupt premise. Some
-- marked tests have a matching poll and need no such premise.
def exactSide (x : Body) (mark due prior priorDue : List Nat) :=
  decide (mark = prior ∧ due = priorDue) && mark.all (Elision.isTest x) && due.all mark.contains

def separate (args : List String) (a b : Image) (i : Nat) : Bool :=
  let terms := NumberAdmission.search args a b
  let fresh := Elision.data 4096 terms a b i
  let old := Elision.data 4096 args a b i
  let x := atIndex a i
  let y := atIndex b i
  let side := fun body left marked prior => exactSide body marked
    (Elision.due body left fresh.plan marked) prior (Elision.due body left old.plan prior)
  Composed.parentOK a b i &&
    side x true fresh.left old.left && side y false fresh.right old.right &&
    (fresh.plan.all (ordinary args a i) ||
      (fresh.left.isEmpty && fresh.right.isEmpty && !(fresh.plan.any (Elision.fork ·.part)) &&
       Composed.orderedFrom 0 0 fresh.plan && Index.validate 4096 terms a.pool x y fresh.plan))

def accept (args : List String) (a b : Image) : Bool :=
  let terms := NumberAdmission.search args a b
  let indices := List.range a.bodies.size
  requested 4096 args && terms != args && Elision.accept 4096 terms a b &&
    indices.any (fun i => !(Elision.leftMask 4096 terms a b i).isEmpty ||
                          !(Elision.rightMask 4096 terms a b i).isEmpty) &&
    indices.any (fun i => !((plans args a b i).all (ordinary args a i))) &&
    indices.all (separate args a b) && covered args a b (plans args a b)

variable {args : List String} {a b : Image} {i n m : Nat} {left right : IBF.Input}
  {H : Type} {host : Host H}

private theorem outside {i : Nat} (bounds : a.bodies.size = b.bodies.size)
    (hi : ¬ i < a.bodies.size) (xs : List String) :
    Elision.data 4096 xs a b i = ⟨[],[],[],0⟩ := by
  have size : b.bodies.size ≤ i := by omega
  have eq : atIndex a i = atIndex b i := by
    simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt hi),Array.getElem?_eq_none size]
  simp [Elision.data,Elision.choose,eq]

structure SameSide (x : Body) (mark due old prior : List Nat) : Prop where
  mask : mark = old
  owed : due = prior
  test : ∀ pc ∈ old, Elision.isTest x pc
  included : ∀ pc ∈ prior, pc ∈ old

private theorem same {x : Body} {p q u v : List Nat} (h : exactSide x p q u v) :
    SameSide x p q u v := by
  simp only [exactSide,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨rfl,rfl⟩,tests⟩,due⟩ := h
  exact ⟨rfl,rfl,tests,due⟩

structure Checked (args : List String) (a b : Image) : Prop where
  permission : requested 4096 args
  linked : Elision.accept 4096 (NumberAdmission.search args a b) a b
  justified : Justified args a b (plans args a b)
  scopeChecks : ∀ i, i < a.bodies.size → separate args a b i
  before : ∀ i, SameSide (atIndex a i) (Elision.leftMask 4096 (NumberAdmission.search args a b) a b i)
      (Elision.leftDue 4096 (NumberAdmission.search args a b) a b i)
      (Elision.leftMask 4096 args a b i) (Elision.leftDue 4096 args a b i)
  after : ∀ i, SameSide (atIndex b i) (Elision.rightMask 4096 (NumberAdmission.search args a b) a b i)
      (Elision.rightDue 4096 (NumberAdmission.search args a b) a b i)
      (Elision.rightMask 4096 args a b i) (Elision.rightDue 4096 args a b i)

theorem checked (ok : accept args a b) : Checked args a b := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨req,_⟩,pass⟩,_⟩,_⟩,scopeChecks⟩,law⟩ := ok
  have size := (Elision.accepted pass).2.1.size
  refine ⟨req,pass,NumberAdmission.justified law ?_,scopeChecks,?_,?_⟩
  · intro i t mem
    apply Classical.byContradiction
    intro hi
    simp [plans,Elision.maps,outside size hi] at mem
  · intro i
    apply same
    by_cases hi : i < a.bodies.size
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (scopeChecks i hi)).1).1).2
    · simp [exactSide,Elision.leftMask,Elision.leftDue,Elision.obligations,Elision.maps,outside size hi,Elision.due]
  · intro i
    apply same
    by_cases hi : i < a.bodies.size
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (scopeChecks i hi)).1).2
    · simp [exactSide,Elision.rightMask,Elision.rightDue,Elision.obligations,Elision.maps,outside size hi,Elision.due]

-- At every such site the entire containing ISeq retains both traces,
-- and is independently checked by the unprojected instruction checker.
theorem numeric (ev : Checked args a b) {t : Point}
    (mem : t ∈ plans args a b i) (other : ordinary args a i t = false) :
    Elision.leftMask 4096 args a b i = [] ∧ Elision.rightMask 4096 args a b i = [] ∧
    Composed.Unambiguous (plans args a b i) ∧
    Pair 4096 (NumberAdmission.search args a b) a.pool (atIndex a i) (atIndex b i) (plans args a b i) ∧
    ∃ q, NumberEvidence.identify args a b i t = some q ∧ NumberEvidence.Valid args a b i t q := by
  have hi : i < a.bodies.size := by
    apply Classical.byContradiction
    intro miss
    simp [plans,Elision.maps,outside (Elision.accepted ev.linked).2.1.size miss] at mem
  have check := (Bool.and_eq_true_iff.mp (ev.scopeChecks i hi)).2
  have notAll : ¬ (plans args a b i).all (ordinary args a i) := by
    intro all
    have matchHere := List.all_eq_true.mp all t mem
    rw [other] at matchHere
    contradiction
  have result := (Bool.or_eq_true_iff.mp check).resolve_left notAll
  simp only [Bool.and_eq_true] at result
  obtain ⟨⟨⟨⟨l,r⟩,_⟩,order⟩,ok⟩ := result
  exact ⟨(ev.before i).mask.symm.trans (List.isEmpty_iff.mp l),
    (ev.after i).mask.symm.trans (List.isEmpty_iff.mp r), Composed.unambiguous order,
    .changed (sound ((Index.validate_eq ..) ▸ ok)),ev.justified mem other⟩

-- This identity is local to the current frame. In particular all of
-- its surviving branches, sends, returns and unwind events are visible,
-- even when entered from an ISeq that has a marked test.
theorem full_step (ev : Checked args a b) {t : Point}
    (mem : t ∈ plans args a b i) (other : ordinary args a i t = false)
    (host : Host H) (stack : List (Saved H)) (top : Cursor H) :
    Jumps.projected a host (Elision.leftMask 4096 args a b) ⟨i,stack,top⟩ =
      advance a host ⟨i,stack,top⟩ ∧
    Jumps.projected b host (Elision.rightMask 4096 args a b) ⟨i,stack,top⟩ =
      advance b host ⟨i,stack,top⟩ := by
  obtain ⟨l,r,_⟩ := numeric ev mem other
  unfold Jumps.projected Jumps.omitted
  cases top.place <;> simp [l,r]

def evaluate (args : List String) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if accept args a b then return some (Frames.count a b)
  return none

def verify (args : List String) (left right : IBF.Input) :=
  evaluate args (readPair args left right)

def dispatch (m : Nat) (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let old := NumberAdmission.dispatch m args prior left right
  if requested m args then
    match old.1 with
    | .ok none =>
      let (inputs,next) := Batch.inputs args old.2 left right
      (evaluate args inputs,some next)
    | _ => old
  else old

theorem dispatch_sound {prior : Option Batch.Saved}
    (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    (NumberAdmission.dispatch m args prior left right).1 = .ok (some n) ∨
      (m = 4096 ∧ verify args left right = .ok (some n)) := by
  unfold dispatch at ok
  dsimp only at ok
  split at ok
  · rename_i req
    split at ok
    · simp only [requested,Bool.and_eq_true,beq_iff_eq] at req
      right
      exact ⟨req.1.1,by simpa only [Batch.inputs_eq,verify] using ok⟩
    · exact .inl ok
  · exact .inl ok

theorem decoded (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept args a b ∧ n = Frames.count a b := by
  cases h : readPair args left right <;>
    simp [verify,evaluate,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · exact ⟨a,b,rfl,by assumption,by cases ok; rfl⟩
  · cases ok

def Results (args : List String) (a b : Image) (host : Host H) (u v : Process H) :=
  VisibleAgreement a b host (Elision.leftMask 4096 args a b) (Elision.rightMask 4096 args a b) u v

private theorem run (ev : Checked args a b) {x y : Nat} {s : State H}
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (need : Elision.Demands (NumberAdmission.search args a b) a (plans args a b) host (start i x s))
    (ca : ∀ j, Elision.ControlsAt a host j) (cb : ∀ j, Elision.ControlsAt b host j)
    (qa : Elision.Silent a host (Elision.leftMask 4096 args a b) (Elision.leftDue 4096 args a b) (start i x s))
    (qb : Elision.Silent b host (Elision.rightMask 4096 args a b) (Elision.rightDue 4096 args a b) (start i y s)) :
    Results args a b host (start i x s) (start i y s) := by
  have link := (Elision.accepted ev.linked).2.1
  have l := funext (fun j => (ev.before j).mask)
  have r := funext (fun j => (ev.after j).mask)
  rw [← l,← funext (fun j => (ev.before j).owed)] at qa
  rw [← r,← funext (fun j => (ev.after j).owed)] at qb
  unfold Results
  rw [← l,← r]
  apply Jumps.visibleAgreement (Elision.simulation link _ need ca cb qa qb)
  refine ⟨.nil,.pc ?_⟩
  rcases first with ⟨rfl,rfl⟩ | option
  · exact (link.connections.bodies i).entry
  · exact (link.connections.bodies i).optional.2 _ option

private theorem started {s : State H} {x y : Nat}
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) :
    Started a (start i x s) ∧ Started b (start i y s) := by
  refine ⟨⟨i,x,s,rfl,?_⟩,⟨i,y,s,rfl,?_⟩⟩
  · rcases first with ⟨rfl,rfl⟩ | mem
    · simp [Origin.entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  · rcases first with ⟨rfl,rfl⟩ | mem
    · simp [Origin.entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).2))

-- All observable results, masks and quiet premises refer to the
-- original declarations. Hints are only used to locate instructions.
theorem binary (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ n = Frames.count a b ∧ Checked args a b ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a b (plans args a b) host (start i x s) →
        (∀ j, Elision.ControlsAt a host j) → (∀ j, Elision.ControlsAt b host j) →
        Elision.Silent a host (Elision.leftMask 4096 args a b) (Elision.leftDue 4096 args a b) (start i x s) →
        Elision.Silent b host (Elision.rightMask 4096 args a b) (Elision.rightDue 4096 args a b) (start i y s) →
        Results args a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,read,pass,count⟩ := decoded ok
  have ev := checked pass
  refine ⟨a,b,read,count,ev,?_⟩
  intro H host i x y s first facts
  exact run ev first (NumberAdmission.demands_of_justified ev.justified (started first).1 facts)

theorem onlyPoll (ev : Checked args a b) (ca : ∀ i, Elision.ControlsAt a host i)
    (cb : ∀ i, Elision.ControlsAt b host i) :
    (∀ i pc, pc ∈ Elision.leftMask 4096 args a b i → Elision.PollOnly a host i pc) ∧
    (∀ i pc, pc ∈ Elision.rightMask 4096 args a b i → Elision.PollOnly b host i pc) := by
  rw [← funext (fun i => (ev.before i).mask),← funext (fun i => (ev.after i).mask)]
  exact (Elision.accepted ev.linked).2.1.onlyPoll ca cb

-- The optional entry report is a second, sufficient interface. As in
-- the ordinary branch checker, calls in this interface are opaque.
theorem entry {α} (f : Context.Scheme α) (ev : Checked args a b)
    {x y : Nat} {s : State H} {cs : List (Context.Claim α)}
    (row : f.gather (NumberAdmission.search args a b) a (plans args a b) i = some cs)
    (closed : Jumps.scopeOK a i ∧ Jumps.scopeOK b i)
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a host) (given : f.Holds (NumberAdmission.search args a b) a host s x cs)
    (qa : Elision.Permits a host (Elision.leftMask 4096 args a b) (Elision.leftDue 4096 args a b) i x s)
    (qb : Elision.Permits b host (Elision.rightMask 4096 args a b) (Elision.rightDue 4096 args a b) i y s) :
    Results args a b host (start i x s) (start i y s) := by
  have link := (Elision.accepted ev.linked).2.1
  have calls' : Scope.Opaque b host := by unfold Scope.Opaque; rw [← link.pool]; exact calls
  obtain ⟨init,init'⟩ := started (s := s) first
  apply run ev first (f.visit row init calls given)
  · intro j l _
    rw [calls j]
  · intro j l _
    rw [calls' j]
  · exact qa.elim (Elision.sufficient init closed.1 calls) id
  · exact qb.elim (Elision.sufficient init' closed.2 calls') id

theorem file {α} (f : Context.Scheme α) (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ Checked args a b ∧
      ∀ rows, f.inventory (NumberAdmission.search args a b) a (plans args a b) = some rows →
        rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
        ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
          ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
            (Jumps.scopeOK a i ∧ Jumps.scopeOK b i) →
            ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
            Scope.Opaque a host → f.Holds (NumberAdmission.search args a b) a host s x cs →
            Elision.Permits a host (Elision.leftMask 4096 args a b) (Elision.leftDue 4096 args a b) i x s →
            Elision.Permits b host (Elision.rightMask 4096 args a b) (Elision.rightDue 4096 args a b) i y s →
            Results args a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,h,pass,_⟩ := decoded ok
  have ev := checked pass
  refine ⟨a,b,h,ev,?_⟩
  intro rows inventory
  obtain ⟨size,gather⟩ := f.indexed inventory
  refine ⟨size,size.trans (Elision.accepted ev.linked).2.1.size,?_⟩
  intro i bound
  have row := List.getElem?_eq_getElem (l := rows) (i := i) (by omega)
  refine ⟨_,row,?_⟩
  intro H host x y s
  exact entry f ev ((gather i bound).trans row)

end Site.Exec.Stack.ScopedPolls
