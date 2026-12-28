import BodyStack
import FrameMove

/-! An execution with explicit frames and an observable input at every
    retained operation outside the local fragment. opt_new has two real
    edges: the ordinary allocation path and the fallback to dispatch.
    Its implementation can choose either edge, change state or raise. -/
namespace Site.Exec.Frames
open Flow Flow.Machine Stack

structure Engine (H : Type) where
  host : Host H
  parent : Nat → View H
  allocate : Pool → Nat → Label → State H → Bool × Move H

def withParent (view : View H) (rt : Services H) : Services H :=
  {rt with vm := reading view rt.vm}

-- History already records the poll on leave. A move must have no
-- attached events. A retained call is always observed, including its
-- receiver, locals, arguments, world and preceding polls/handlers.
def localOp (l : Label) : Bool :=
  !GuardFlow.hasCall l &&
    (l.opcode == "leave" || (l.event == 0 && ["getlocal_WC_0","getlocal_WC_1","setlocal_WC_0","swap",
      "putnil","putself","putobject","putobject_INT2FIX_0_","putobject_INT2FIX_1_"].contains l.opcode))

theorem no_call {l : Label} (ok : localOp l) : GuardFlow.hasCall l = false := by
  simp only [localOp,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ok.1

theorem no_dispatch {l : Label} (ok : localOp l) : (l.opcode == "opt_new") = false := by
  by_cases h : l.opcode = "opt_new"
  · simp [localOp,h] at ok
  · simp [h]

abbrev Visit (H : Type) := Nat × Label × State H × History
abbrev Journal (H : Type) := List (Visit H)
abbrev Run (H : Type) := Process H × Journal H

variable {H : Type}

def execute (a : Image) (u : Engine H) (i : Nat) (rest : List (Saved H))
    (x : Nat) (op : Op) (s : State H) (log : History) : Process H :=
  if op.label.opcode == "opt_new" then
    let (poll,out) := u.allocate a.pool i op.label s
    ⟨i,rest,action (atIndex a i) op (record log ⟨op.label,s.stack,poll⟩) out⟩
  else if !GuardFlow.hasCall op.label || u.host.router.allow a.pool i op.label then
    ⟨i,rest,tick a.pool (withParent (u.parent i) (service u.host i)) (atIndex a i) ⟨.pc x s,log⟩⟩
  else invoke a u.host i rest op s log

def advance (a : Image) (u : Engine H) : Run H → Run H
  | (⟨i,rest,⟨.pc x s,log⟩⟩,visits) =>
    match fetch (atIndex a i) x with
    | none => (⟨i,rest,⟨.done .invalid,log⟩⟩,visits)
    | some op =>
      (execute a u i rest x op s log,
       if localOp op.label then visits else (i,op.label,s,log) :: visits)
  | (m,visits) => (Stack.advance a u.host m,visits)

def embed (i : Nat) (rest : List (Saved H)) (visits : Journal H) (c : Cursor H) : Run H :=
  (⟨i,rest,c⟩,visits)

theorem embeds (a : Image) (u : Engine H) (i : Nat) (rest : List (Saved H)) (visits : Journal H) :
    Embeds a.pool (withParent (u.parent i) (service u.host i)) (atIndex a i) localOp (advance a u) (embed i rest visits) := by
  intro pc s log op here yes
  simp only [embed,advance,here,execute,yes,no_dispatch yes,no_call yes]
  rfl

def Related (maps : Maps) (x y : Run H) := Together maps x.1 y.1 ∧ x.2 = y.2

-- All common operations have matching fallthrough and taken edges.
-- The extra allocation edge must work for arbitrary results on every
-- visit. This includes exceptions before control reaches either edge.
private theorem action_pair {r : Links} {x y : Op} {a b : Body}
    (closed : Closed r a b) (dst : targets r x.dest y.dest)
    (fall : r (nextPC x) (nextPC y)) (log : History) (move : Move H) :
    Aligned r (action a x log move) (action b y log move) := by
  cases move with
  | stop => exact .finish (closed _ _ fall) _ _
  | take k =>
    simp only [action]
    split
    · apply Aligned.pc
      cases hx : x.dest <;> cases hy : y.dest <;>
        simp [targets,hx,hy] at dst ⊢ <;> assumption
    · exact .pc fall

variable {a b : Image} {maps : Maps} {u : Engine H}

theorem execute_pair (conn : Connections a b maps)
    {i j k : Nat} {l r : List (Saved H)} {x y : Op} (rest : Pending maps l r)
    (hx : fetch (atIndex a i) j = some x) (hy : fetch (atIndex b i) k = some y)
    (same : x.label = y.label) (dst : targets (links (maps i)) x.dest y.dest)
    (fall : links (maps i) (nextPC x) (nextPC y)) (s : State H) (log : History) :
    Together maps (execute a u i l j x s log) (execute b u i r k y s log) := by
  simp only [execute,same,← conn.pool]
  split
  · exact ⟨rest,action_pair (conn.bodies i).closed dst fall _ _⟩
  split
  · exact ⟨rest,common a.pool (withParent (u.parent i) (service u.host i)) (conn.bodies i).closed hx hy same dst fall s log⟩
  · exact invoke_pair conn u.host rest same fall s log

def Steps (a b : Image) (maps : Maps) : Prop :=
  ∀ {H : Type} (u : Engine H) i j k, links (maps i) j k → ∀ s log,
    Transit a.pool (withParent (u.parent i) (service u.host i)) (atIndex a i) (atIndex b i) (links (maps i)) localOp j k s log

theorem simulation (conn : Connections a b maps) (checked : Steps a b maps)
    {x y : Run H} (entry : Related maps x y) :
    Sync (advance a u) (advance b u) (Related maps) x y := by
  apply synchronize entry
  rintro ⟨m,visits⟩ ⟨m',visits'⟩ _ ⟨top,eq⟩
  change visits = visits' at eq
  subst visits'
  change Together maps m m' at top
  obtain @⟨i,l,r,_,_,rest,t⟩ := top
  cases t with
  | @pc j k s log entryPC =>
    cases checked u i j k entryPC s log with
    | missing hx hy =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      simp only [walk,advance,hx,hy]
      exact ⟨⟨rest,.done⟩,rfl⟩
    | @shared x y hx hy same dst fall =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      simp only [walk,advance,hx,hy]
      exact ⟨execute_pair conn rest hx hy same dst fall s log,by simp [same]⟩
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      rw [conn.pool] at right
      have first := left.embed (embeds a u i l visits)
      have last := right.embed (embeds b u i r visits)
      unfold embed at first last
      rw [first,last]
      exact ⟨⟨rest,aligned⟩,rfl⟩
  | @trap ls rs v s log rows =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    simp only [walk,advance,Stack.advance]
    generalize left : ls.find? _ = first
    generalize right : rs.find? _ = second
    have picked := catching rows (u.host.reason i v s)
    rw [left,right] at picked
    cases picked with
    | none =>
      cases u.host.pop i v s with
      | ok => exact ⟨⟨rest,.done⟩,rfl⟩
      | error pair => cases pair; exact ⟨⟨rest,.trap rows⟩,rfl⟩
    | some row => exact ⟨enter_pair conn u.host rest row v s log,rfl⟩
  | @done out log =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    cases rest with
    | nil => exact ⟨⟨.nil,.done⟩,rfl⟩
    | cons pc tail => exact ⟨⟨tail,resume_pair conn u.host pc out log⟩,rfl⟩

theorem journal_more (x : Run H) : x.2 <:+ (advance a u x).2 := by
  obtain ⟨⟨i,rest,place,log⟩,visits⟩ := x
  cases place <;> simp only [advance] <;>
    repeat' first | split | exact List.suffix_rfl | exact List.suffix_cons _ _

def history (x : Run H) := x.1.top.history

theorem history_more (x : Run H) : history x <:+ history (advance a u x) := by
  obtain ⟨⟨i,rest,place,log⟩,visits⟩ := x
  cases place with
  | pc pc s =>
    simp only [history,advance]
    split
    · exact List.suffix_rfl
    simp only [execute]
    split
    · simp only [record,action,finish]
      repeat' first | split | exact List.suffix_rfl | exact List.suffix_cons _ _
    split
    · exact Exec.more (p := a.pool) (rt := withParent (u.parent i) (service u.host i)) (a := atIndex a i) ⟨.pc pc s,log⟩
    · simp only [invoke]
      repeat' first | split | exact List.suffix_cons _ _ | exact List.suffix_rfl
  | trap rows v s =>
    exact Stack.more (a := a) (host := u.host) ⟨i,rest,⟨.trap rows v s,log⟩⟩
  | done out =>
    exact Stack.more (a := a) (host := u.host) ⟨i,rest,⟨.done out,log⟩⟩

def Returns (a : Image) (u : Engine H) (x : Run H)
    (i : Nat) (v : Result H) (log : History) (visits : Journal H) :=
  ∃ k, walk (advance a u) k x = (⟨i,[],⟨.done v,log⟩⟩,visits)

def Diverges (a : Image) (u : Engine H) (x : Run H) :=
  ∀ i v log visits, ¬Returns a u x i v log visits

def Valid (a : Image) (u : Engine H) (x : Run H) :=
  ∀ i log visits, ¬Returns a u x i .invalid log visits

def Observes {E : Type} (a : Image) (u : Engine H) (x : Run H) (get : Run H → List E) (events : List E) :=
  ∃ k, events.reverse <:+ get (walk (advance a u) k x)

structure Agreement (a b : Image) (u : Engine H) (x y : Run H) : Prop where
  returns : ∀ i v log visits, Returns a u x i v log visits ↔ Returns b u y i v log visits
  diverges : Diverges a u x ↔ Diverges b u y
  valid : Valid a u x ↔ Valid b u y
  polls : ∀ events, Observes a u x history events ↔ Observes b u y history events
  inputs : ∀ visits, Observes a u x Prod.snd visits ↔ Observes b u y Prod.snd visits

theorem agreement (conn : Connections a b maps) (checked : Steps a b maps)
    {x y : Run H} (entry : Related maps x y) : Agreement a b u x y := by
  have sync := simulation (u := u) conn checked entry
  have returns : ∀ i v log visits, Returns a u x i v log visits ↔ Returns b u y i v log visits := by
    intro i v log visits
    apply sync.returns _ rfl rfl
    rintro ⟨m,j⟩ ⟨n,k⟩ ⟨top,eq⟩
    change Together maps m n at top
    change j = k at eq
    subst k
    obtain ⟨pending,aligned⟩ := top
    cases pending <;> cases aligned <;> simp
  refine ⟨returns,by simp only [Diverges,returns],by simp only [Valid,returns],?_,?_⟩
  · apply sync.observes history history_more history_more
    rintro ⟨l,_⟩ ⟨r,_⟩ ⟨top,_⟩
    change Together maps l r at top
    cases top with
    | intro _ eq => exact eq.history
  · exact sync.observes Prod.snd journal_more journal_more fun _ _ h => h.2

end Site.Exec.Frames
