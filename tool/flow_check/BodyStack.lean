import BodyCalls

/-! An explicit stack of active ISeqs. Rescue and ensure use the
    one-based child reference in the original exception table. The
    parent's updated PC and saved stack survive arbitrary child steps. -/
namespace Site.Exec.Stack
open Flow Flow.Machine

-- Captured environments, exception state and unmodelled primitives
-- remain parameters. Neither a capture nor a restore chooses a PC.
structure Host (H : Type) where
  vm : Nat → Runtime H
  reason : Nat → Value → State H → Reason
  payload : Nat → Value → State H → Value
  -- Interrupting a pop changes the reason and retries lookup in the
  -- same frame. There is no bound on the number of such interruptions.
  pop : Nat → Value → State H → Except (Value × State H) (Result H)
  capture : Nat → Nat → Value → State H → H
  restore : Nat → Nat → Value → State H → State H → Array Value × H
  router : Router H := {}

structure Saved (H : Type) where
  index : Nat
  pc : Nat
  reserved : Bool
  -- Only handlers carry an exception token and capture their parent.
  token : Option Value
  state : State H

structure Process (H : Type) where
  index : Nat
  rest : List (Saved H)
  top : Cursor H

variable {H : Type}

-- The callback is unreachable. An actual child runs in the same machine.
def service (host : Host H) (i : Nat) : Services H :=
  ⟨host.vm i,host.reason i,host.payload i,fun _ _ _ => .invalid,fun _ _ => .invalid⟩

def start (i pc : Nat) (s : State H) : Process H := ⟨i,[],⟨.pc pc s,[]⟩⟩

def enter (image : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (h : Handler) (v : Value) (s : State H) (log : History) : Process H :=
  if h.kind == 3 || h.kind == 5 then
    let base := s.stack.drop (s.stack.length - h.sp)
    let log' := Mark.handler h.kind h.child h.sp v base :: log
    if !depthOK h s.stack.length || h.child == 0 then ⟨i,rest,⟨.done .invalid,log'⟩⟩
    else
      let j := h.child-1
      let saved := {s with stack := base}
      let arg : State H := ⟨[],#[v],s.self,host.capture i j v saved⟩
      ⟨j,⟨i,h.cont,decide (s.stack.length < h.sp),some v,saved⟩ :: rest,⟨.pc 0 arg,log'⟩⟩
  else
    ⟨i,rest,handle (service host i) (atIndex image i) h v s log⟩

def back (image : Image) (host : Host H) (i : Nat) (saved : Saved H)
    (r : Result H) (log : History) : Cursor H :=
  let restore := fun (t : State H) =>
    match saved.token with
    | none => {saved.state with world := t.world}
    | some token =>
      let (locals,world) := host.restore saved.index i token saved.state t
      {saved.state with locals,world}
  match r with
  | .returned v t =>
    if saved.reserved then ⟨.done .invalid,log⟩ else ⟨.pc saved.pc (put (restore t) v),log⟩
  | .raised v t => ⟨.trap (active (atIndex image saved.index) saved.pc) v (restore t),log⟩
  | .invalid => ⟨.done .invalid,log⟩

def invoke (image : Image) (host : Host H) (i : Nat) (rest : List (Saved H))
    (op : Op) (s : State H) (log : History) : Process H :=
  match prepare host.router image.pool (signatures image) i op.label s with
  | none => ⟨i,rest,⟨.done .invalid,log⟩⟩
  | some q =>
    match (entries (atIndex image q.target))[q.ordinal]? with
    | none => ⟨i,rest,⟨.done .invalid,log⟩⟩
    | some pc =>
      ⟨q.target,⟨i,nextPC op,false,none,q.caller⟩ :: rest,⟨.pc pc q.callee,q.event :: log⟩⟩

def advance (image : Image) (host : Host H) : Process H → Process H
  | ⟨i,rest,⟨.pc x s,log⟩⟩ =>
    match fetch (atIndex image i) x with
    | none => ⟨i,rest,⟨.done .invalid,log⟩⟩
    | some op =>
      if host.router.allow image.pool i op.label then
        ⟨i,rest,tick image.pool (service host i) (atIndex image i) ⟨.pc x s,log⟩⟩
      else invoke image host i rest op s log
  | ⟨i,rest,⟨.trap rows v s,log⟩⟩ =>
    match rows.find? (catches (host.reason i v s)) with
    | none =>
      match host.pop i v s with
      | .ok out => ⟨i,rest,⟨.done out,.unwind v :: log⟩⟩
      | .error (e,t) => ⟨i,rest,⟨.trap rows e t,.unwind v :: log⟩⟩
    | some h => enter image host i rest h v s log
  | ⟨i,[],⟨.done r,log⟩⟩ => ⟨i,[],⟨.done r,log⟩⟩
  | ⟨i,k :: rest,⟨.done r,log⟩⟩ => ⟨k.index,rest,back image host i k r log⟩

def run (image : Image) (host : Host H) := walk (advance image host)

-- Conditions range over visits made by this run only, including visits
-- after retry and visits inside a nested rescue or ensure.
def Conditions (args : List String) (image : Image) (maps : Maps) (host : Host H)
    (initial : Process H) :=
  ∀ n i rest pc s log, run image host n initial = ⟨i,rest,⟨.pc pc s,log⟩⟩ →
    ∀ t ∈ maps i, t.x = pc → Need args image.pool (host.vm i) s log t.part ∧
      localOnly (host.router.allow image.pool i) t.part

inductive Pending (maps : Maps) : List (Saved H) → List (Saved H) → Prop where
  | nil : Pending maps [] []
  | cons {i x y gap v s l r} : links (maps i) x y → Pending maps l r →
      Pending maps (⟨i,x,gap,v,s⟩ :: l) (⟨i,y,gap,v,s⟩ :: r)

inductive Together (maps : Maps) : Process H → Process H → Prop where
  | intro {i l r x y} : Pending maps l r → Aligned (links (maps i)) x y →
      Together maps ⟨i,l,x⟩ ⟨i,r,y⟩

variable {m : Nat} {args : List String} {a b : Image} {maps : Maps}

theorem catching {r : Links} {x y : List Handler} (same : Rows r x y) (why : Reason) :
    Option.Rel (Row r) (x.find? (catches why)) (y.find? (catches why)) := by
  induction same with
  | nil => exact .none
  | @cons l k _ _ row _ ih =>
    have eq : catches why l = catches why k := by simp only [catches,row.2.1]
    rw [List.find?_cons,List.find?_cons,eq]
    cases catches why k
    · exact ih
    · exact .some row

theorem enter_pair (linked : Connections a b maps) (host : Host H)
    {i : Nat} {l r : List (Saved H)} {x y : Handler} (rest : Pending maps l r)
    (row : Row (links (maps i)) x y) (v : Value) (s : State H) (log : History) :
    Together maps (enter a host i l x v s log) (enter b host i r y v s log) := by
  by_cases child : (x.kind == 3 || x.kind == 5) = true
  · have right : (y.kind == 3 || y.kind == 5) = true := by rw [← row.2.1]; exact child
    simp only [enter,depthOK,right,if_true,row.1,row.2.1,row.2.2.1]
    split
    · exact ⟨rest,.done⟩
    · exact ⟨.cons row.2.2.2 rest,.pc (linked.bodies _).entry⟩
  · have right : ¬(y.kind == 3 || y.kind == 5) = true := by rw [← row.2.1]; exact child
    simp only [enter,if_neg child,if_neg right]
    exact ⟨rest,handle_same (linked.bodies i).closed row _ v s log⟩

theorem resume_pair (linked : Connections a b maps) (host : Host H)
    {i j x y : Nat} {gap : Bool} {s : State H} {v : Option Value} (pc : links (maps j) x y)
    (out : Result H) (log : History) :
    Aligned (links (maps j)) (back a host i ⟨j,x,gap,v,s⟩ out log) (back b host i ⟨j,y,gap,v,s⟩ out log) := by
  cases out with
  | returned => cases gap; exact .pc pc; exact .done
  | raised => exact .trap ((linked.bodies j).closed x y pc)
  | invalid => exact .done

theorem invoke_pair (linked : Connections a b maps) (host : Host H)
    {i : Nat} {l r : List (Saved H)} {x y : Op} (rest : Pending maps l r)
    (same : x.label = y.label) (next : links (maps i) (nextPC x) (nextPC y))
    (s : State H) (log : History) :
    Together maps (invoke a host i l x s log) (invoke b host i r y s log) := by
  simp only [invoke,same,prepare_same linked]
  cases prepare host.router b.pool (signatures b) i y.label s with
  | none => exact ⟨rest,.done⟩
  | some q =>
    simp only
    have entries := entry_at linked q.target q.ordinal
    generalize (Exec.entries (atIndex a q.target))[q.ordinal]? = left at *
    generalize (Exec.entries (atIndex b q.target))[q.ordinal]? = right at *
    cases entries with
    | none => exact ⟨rest,.done⟩
    | some pc => exact ⟨.cons next rest,.pc pc⟩

theorem embeds (a : Image) (host : Host H) (i : Nat) (rest : List (Saved H)) :
    Embeds a.pool (service host i) (atIndex a i) (host.router.allow a.pool i)
      (advance a host) (Process.mk i rest) := by
  intro pc s log op here yes
  simp only [advance,here,yes,if_true]

-- Erase only the obligations on structural rows, never the rows of
-- the PC relation. In particular a checked leave still runs and its
-- saved successor still selects the handlers for an interrupt.
def needsContract : Part → Bool
  | .same | .endPC | .terminal _ => false
  | _ => true

def obligations (maps : Maps) : Maps :=
  fun i => (maps i).filter (needsContract ·.part)

theorem Conditions.restrict {host : Host H} {x : Process H}
    (h : Conditions args a maps host x) : Conditions args a (obligations maps) host x :=
  fun n i rest pc s log seen t mem => h n i rest pc s log seen t (List.mem_filter.mp mem).1

-- The router is an arbitrary parameter of the stack machine. Even a
-- router that intercepts a leave cannot distinguish the two versions:
-- neither leave can be prepared as a send.
private theorem visit {x y : Body} {w : Plan} {p : Pool} {rt : Services H}
    {allow : Label → Bool} {j k : Nat} {s : State H} {log : History}
    (row : Pair m args p x y w) (atPC : links w j k)
    (need : ∀ t ∈ w.filter (needsContract ·.part), t.x = j →
      Need args p rt.vm s log t.part ∧ localOnly allow t.part) :
    Transit p rt x y (links w) allow j k s log ∨
    ∃ e, fetch x j = some (Terminal.op j e) ∧ fetch y k = some (Terminal.op k e) ∧
      allow (plain "leave" e) = false := by
  cases row with
  | same => exact .inl (Pair.transit (m := m) (args := args) .same atPC (by simp))
  | changed v =>
    rw [v.links_eq] at atPC ⊢
    obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp atPC
    have ok := v.checked
    simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
    have here := ok.2 t mem
    suffices (Need args p rt.vm s log t.part ∧ localOnly allow t.part) ∨
        (∃ e, t.part = .terminal e ∧ allow (plain "leave" e) = false) by
      rcases this with ⟨h,pass⟩ | ⟨e,kind,no⟩
      · exact .inl (point (Exec.closed ok.1.2) here h pass)
      · simp only [checkPoint,checkUsing,kind,Terminal.check,Bool.and_eq_true,decide_eq_true_eq] at here
        exact .inr ⟨e,here.1.1,here.1.2,no⟩
    by_cases external : needsContract t.part
    · exact .inl (need t (List.mem_filter.mpr ⟨mem,external⟩) rfl)
    cases kind : t.part <;> simp [kind,needsContract,Need,localOnly] at external ⊢

theorem simulate (linked : LinkedImage m args a b maps)
    {host : Host H} {x y : Process H} (entry : Together maps x y)
    (need : Conditions args a (obligations maps) host x) :
    Sync (advance a host) (advance b host) (Together maps) x y := by
  apply synchronize entry
  rintro u v ⟨n,reach⟩ eq
  obtain @⟨i,l,r,_,_,rest,top⟩ := eq
  cases top with
  | @pc j k s log entryPC =>
    have conditions := need n i l j s log reach
    obtain step | ⟨e,hx,hy,no⟩ := visit (rt := service host i) (linked.bodies i) entryPC conditions
    case inr =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      simp only [walk,advance,hx,hy,← linked.pool,Terminal.op,no,Bool.false_eq_true,if_false]
      exact ⟨rest,.done⟩
    cases step with
    | missing hx hy =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      simp only [walk,advance,hx,hy]
      exact ⟨rest,.done⟩
    | @shared x y hx hy same targets cont =>
      refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
      simp only [walk,advance,hx,hy,same,← linked.pool]
      split
      · exact ⟨rest,common a.pool (service host i) (linked.bodies i).closed hx hy same targets cont s log⟩
      · exact invoke_pair linked.connections host rest same cont s log
    | localSteps hop =>
      obtain ⟨n,m,_,_,hn,hm,left,right,aligned⟩ := hop
      refine ⟨n,m,hn,hm,?_⟩
      rw [left.embed (embeds a host i l)]
      rw [linked.pool] at right
      rw [right.embed (embeds b host i r)]
      exact ⟨rest,aligned⟩
  | @trap ls rs v s log rows =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    simp only [walk,advance]
    have picked := catching rows (host.reason i v s)
    generalize ls.find? _ = first at *
    generalize rs.find? _ = second at *
    cases picked with
    | none =>
      cases host.pop i v s with
      | ok => exact ⟨rest,.done⟩
      | error pair => cases pair; exact ⟨rest,.trap rows⟩
    | some row => exact enter_pair linked.connections host rest row v s log
  | @done out log =>
    refine ⟨1,1,Nat.one_pos,Nat.one_pos,?_⟩
    cases rest with
    | nil => exact ⟨.nil,.done⟩
    | cons pc tail => exact ⟨tail,resume_pair linked.connections host pc out log⟩

theorem simulation (linked : LinkedImage m args a b maps)
    {host : Host H} {x y : Process H} (entry : Together maps x y)
    (need : Conditions args a maps host x) :
    Sync (advance a host) (advance b host) (Together maps) x y :=
  simulate linked entry need.restrict

theorem more {a : Image} {host : Host H} (x : Process H) :
    x.top.history <:+ (advance a host x).top.history := by
  obtain ⟨i,rest,⟨place,log⟩⟩ := x
  cases place with
  | pc pc s =>
    simp only [advance]
    split
    · exact List.suffix_rfl
    split
    · exact Exec.more (p := a.pool) (rt := service host i) (a := atIndex a i) ⟨.pc pc s,log⟩
    · simp only [invoke]
      repeat' first | split | exact List.suffix_cons _ _ | exact List.suffix_rfl
  | done out =>
    cases rest <;> cases out <;> simp only [advance,back] <;>
      repeat' first | split | exact List.suffix_rfl
  | trap rows v s =>
    simp only [advance,enter,handle,finish]
    repeat' first | split | exact List.suffix_cons _ _

def Returns (a : Image) (host : Host H) (x : Process H) (i : Nat) (v : Result H) (log : History) :=
  ∃ k, run a host k x = ⟨i,[],⟨.done v,log⟩⟩

def Observes (a : Image) (host : Host H) (x : Process H) (events : List Mark) :=
  ∃ k, events.reverse <:+ (run a host k x).top.history

def Diverges (a : Image) (host : Host H) (x : Process H) :=
  ∀ i v log, ¬Returns a host x i v log

def Valid (a : Image) (host : Host H) (x : Process H) :=
  ∀ i log, ¬Returns a host x i .invalid log

structure Agreement (a b : Image) (host : Host H) (x y : Process H) : Prop where
  returns : ∀ i v log, Returns a host x i v log ↔ Returns b host y i v log
  diverges : Diverges a host x ↔ Diverges b host y
  valid : Valid a host x ↔ Valid b host y
  observes : ∀ events, Observes a host x events ↔ Observes b host y events

theorem agreement_of_obligations (linked : LinkedImage m args a b maps)
    {host : Host H} {x y : Process H} (entry : Together maps x y)
    (need : Conditions args a (obligations maps) host x) : Agreement a b host x y := by
  have sync := simulate linked entry need
  have returns : ∀ i v log, Returns a host x i v log ↔ Returns b host y i v log := by
    intro i v log
    apply sync.returns _ rfl rfl
    intro _ _ h
    obtain ⟨pending,top⟩ := h
    cases pending <;> cases top <;> simp
  refine ⟨returns,by simp only [Diverges,returns],by simp only [Valid,returns],?_⟩
  apply sync.observes (fun x => x.top.history) more more
  rintro _ _ ⟨_,eq⟩
  exact eq.history

theorem agreement (linked : LinkedImage m args a b maps)
    {host : Host H} {x y : Process H} (entry : Together maps x y)
    (need : Conditions args a maps host x) : Agreement a b host x y :=
  agreement_of_obligations linked entry need.restrict

-- All frames use their own checked PCs, including changed handler
-- bodies. The input to the theorem is the production IBF decision.
theorem binary {left right : IBF.Input} {n : Nat}
    (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧
      LinkedImage m args a b (plans m args a b) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Conditions args a (plans m args a b) host (start i x s) →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,proof⟩ := linked_image ok
  refine ⟨a,b,l,proof,?_⟩
  intro H host i x y s entry conditions
  apply agreement proof _ conditions
  refine ⟨.nil,.pc ?_⟩
  rcases entry with ⟨rfl,rfl⟩ | option
  · exact (proof.bodies i).entry
  · exact (proof.bodies i).optional.2 _ option

end Site.Exec.Stack
