import BodyMachine

/-! A stuttering simulation with positive progress on each side.
    A proof for a finite horizon alone would miss a loop on one side. -/
namespace Site.Exec
open Flow Flow.Machine

abbrev Links := Nat → Nat → Bool

def Row (r : Links) (a b : Handler) : Prop :=
  a.child = b.child ∧ a.kind = b.kind ∧ a.sp = b.sp ∧ r a.cont b.cont

inductive Rows (r : Links) : List Handler → List Handler → Prop where
  | nil : Rows r [] []
  | cons {x y xs ys} : Row r x y → Rows r xs ys → Rows r (x :: xs) (y :: ys)

def Closed (r : Links) (a b : Body) :=
  ∀ x y, r x y → Rows r (active a x) (active b y)

variable {H : Type} {p : Pool} {rt : Services H} {a b : Body} {r : Links}

inductive Aligned (r : Links) : Cursor H → Cursor H → Prop where
  | pc {x y s log} : r x y → Aligned r ⟨.pc x s,log⟩ ⟨.pc y s,log⟩
  | trap {x y v s log} : Rows r x y → Aligned r ⟨.trap x v s,log⟩ ⟨.trap y v s,log⟩
  | done {result log} : Aligned r ⟨.done result,log⟩ ⟨.done result,log⟩

theorem Aligned.history {x y : Cursor H} (h : Aligned r x y) : x.history = y.history := by
  cases h <;> rfl

theorem Aligned.finish {x y : List Handler} (eq : Rows r x y) (log : History) (v : Result H) :
    Aligned r (Exec.finish x log v) (Exec.finish y log v) := by
  cases v
  · exact .done
  · exact .trap eq
  · exact .done

theorem handle_same (closed : Closed r a b) {x y : Handler} (row : Row r x y)
    (rt : Services H) (v : Value) (s : State H) (log : History) :
    Aligned r (handle rt a x v s log) (handle rt b y v s log) := by
  obtain ⟨child,kind,stack,cont⟩ := row
  have activeRows := closed _ _ cont
  unfold handle depthOK
  rw [child,kind,stack]
  dsimp only
  split
  · exact .done
  split
  · cases rt.child y.child v {s with stack := s.stack.drop (s.stack.length - y.sp)} with
    | returned => simp only; split; exact .done; exact .pc cont
    | _ => exact .finish activeRows _ _
  · exact .pc cont

theorem trapping (p : Pool) (rt : Services H) (closed : Closed r a b)
    {x y : List Handler} (rows : Rows r x y) (v : Value) (s : State H) (log : History) :
    Aligned r (tick p rt a ⟨.trap x v s,log⟩) (tick p rt b ⟨.trap y v s,log⟩) := by
  simp only [tick]
  induction rows with
  | nil => exact .done
  | @cons x y xs ys h _ ih =>
    have same : catches (rt.reason v s) x = catches (rt.reason v s) y := by
      simp only [catches,h.2.1]
    rw [List.find?_cons,List.find?_cons,same]
    cases catches (rt.reason v s) y
    · exact ih
    · exact handle_same closed h rt v s log

def Progress (p : Pool) (rt : Services H) (a b : Body) (r : Links) (x y : Cursor H) :=
  ∃ n m, 0 < n ∧ 0 < m ∧ Aligned r (atTime p rt a n x) (atTime p rt b m y)

theorem Progress.one {x y : Cursor H}
    (eq : Aligned r (tick p rt a x) (tick p rt b y)) :
    Progress p rt a b r x y := ⟨1,1,Nat.one_pos,Nat.one_pos,eq⟩

-- Reuse a word-PC proof inside a larger machine. Stop before a trap
-- or return. These steps must be performed by the enclosing machine,
-- which may push a real child frame instead of invoking a callback.
def segment (p : Pool) (rt : Services H) (a : Body) : Nat → Cursor H → Cursor H
  | 0, c => c
  | n+1, ⟨.pc pc s,log⟩ => segment p rt a n (tick p rt a ⟨.pc pc s,log⟩)
  | _+1, c => c

variable {T : Type} {move : T → T}

def Embeds (p : Pool) (rt : Services H) (a : Body) (move : T → T) (embed : Cursor H → T) :=
  ∀ i s log, move (embed ⟨.pc i s,log⟩) = embed (tick p rt a ⟨.pc i s,log⟩)

private theorem embed_some {embed : Cursor H → T} (step : Embeds p rt a move embed)
    (n : Nat) (c : Cursor H) :
    ∃ k, walk move k (embed c) = embed (segment p rt a n c) := by
  induction n generalizing c with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨place,log⟩ := c
    cases place with
    | pc i s =>
      obtain ⟨k,h⟩ := ih (tick p rt a ⟨.pc i s,log⟩)
      exact ⟨k+1,by rw [walk,step,segment,h]⟩
    | _ => exact ⟨0,rfl⟩

theorem embed_progress {embed : Cursor H → T} (step : Embeds p rt a move embed)
    {n : Nat} (pos : 0 < n) (i : Nat) (s : State H) (log : History) :
    ∃ k, 0 < k ∧ walk move k (embed ⟨.pc i s,log⟩) = embed (segment p rt a n ⟨.pc i s,log⟩) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨k,h⟩ := embed_some step n (tick p rt a ⟨.pc i s,log⟩)
    exact ⟨k+1,Nat.succ_pos _,by rw [walk,step,segment,h]⟩

def Hop (p : Pool) (rt : Services H) (a b : Body) (r : Links) (x y : Nat) (s : State H) (log : History) :=
  ∃ n m, 0 < n ∧ 0 < m ∧ Aligned r (segment p rt a n ⟨.pc x s,log⟩)
    (segment p rt b m ⟨.pc y s,log⟩)

theorem Hop.one {i j : Nat} {s : State H} {log : History}
    (eq : Aligned r (tick p rt a ⟨.pc i s,log⟩) (tick p rt b ⟨.pc j s,log⟩)) :
    Hop p rt a b r i j s log := ⟨1,1,Nat.one_pos,Nat.one_pos,eq⟩

theorem Hop.progress {i j : Nat} {s : State H} {log : History}
    (h : Hop p rt a b r i j s log) : Progress p rt a b r ⟨.pc i s,log⟩ ⟨.pc j s,log⟩ := by
  obtain ⟨n,m,hn,hm,aligned⟩ := h
  obtain ⟨u,hu,left⟩ := embed_progress (show Embeds p rt a (tick p rt a) id from fun _ _ _ => rfl) hn i s log
  obtain ⟨v,hv,right⟩ := embed_progress (show Embeds p rt b (tick p rt b) id from fun _ _ _ => rfl) hm j s log
  simp only [id_eq] at left right
  refine ⟨u,v,hu,hv,?_⟩
  unfold atTime
  rw [left,right]
  exact aligned


def Cofinal (p : Pool) (rt : Services H) (a b : Body) (r : Links) (x y : Cursor H) :=
  Sync (tick p rt a) (tick p rt b) (Aligned r) x y

theorem cofinal {x y : Cursor H} (start : Aligned r x y)
    (next : ∀ i j, Reaches p rt a x i → Aligned r i j → Progress p rt a b r i j) :
    Cofinal p rt a b r x y := synchronize start next

theorem Cofinal.returns {x y : Cursor H} (h : Cofinal p rt a b r x y) (v : Result H) (log : History) :
    Returns p rt a x v log ↔ Returns p rt b y v log := by
  apply Sync.returns h _ rfl rfl
  intro _ _ eq
  cases eq <;> simp

theorem more (x : Cursor H) : x.history <:+ (tick p rt a x).history := by
  obtain ⟨place,log⟩ := x
  cases place with
  | done => exact List.suffix_rfl
  | trap rows v s =>
    simp only [tick,handle,finish]
    repeat' first | split | exact List.suffix_cons _ _
  | pc pc s =>
    simp only [tick,action,record,finish]
    repeat' first | split | exact List.suffix_cons _ _ | exact List.suffix_rfl

theorem Cofinal.observes {x y : Cursor H} (h : Cofinal p rt a b r x y) (events : List Mark) :
    Observes p rt a x events ↔ Observes p rt b y events :=
  Sync.observes h Cursor.history more more (fun _ _ eq => eq.history) events

-- Equality includes complete final state. Never use two invalid
-- executions as a witness of a valid computation.
structure Agreement (p : Pool) (rt : Services H) (a b : Body) (x y : Cursor H) : Prop where
  returns : ∀ v log, Returns p rt a x v log ↔ Returns p rt b y v log
  diverges : Diverges p rt a x ↔ Diverges p rt b y
  valid : Valid p rt a x ↔ Valid p rt b y
  observes : ∀ events, Observes p rt a x events ↔ Observes p rt b y events

theorem Cofinal.agreement {x y : Cursor H} (h : Cofinal p rt a b r x y) :
    Agreement p rt a b x y :=
  ⟨h.returns,by simp only [Diverges,h.returns],by simp only [Valid,h.returns],h.observes⟩

end Site.Exec
