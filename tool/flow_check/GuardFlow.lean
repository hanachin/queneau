import GuardTrail

/-! A path-sensitive comparison. Success carries a proof for arbitrary
    initial locals and common primitive and interrupt implementations.
    A work or depth limit can only turn a candidate into a refusal. -/
namespace Flow.GuardFlow
open Machine Facts

variable {H : Type} {f : Env} {s : State H} {g h : Graph} {x y : Nat} {p : Pool}

private def topInfo (f : Env) : Info :=
  match f.stack with
  | [] => {}
  | c :: _ =>
    match c.slot with
    | none => c.info
    | some i =>
      let a := f.locals i
      ⟨c.info.nonNil || a.nonNil, c.info.nonFalse || a.nonFalse, c.info.falsy || a.falsy⟩

private theorem top_ok (hs : Holds f s)
    (test : (topInfo f).nonNil ∨ (topInfo f).nonFalse) :
    ∃ v vs, s.stack = v :: vs ∧ (topInfo f).ok v := by
  have fit := hs.1
  unfold topInfo at *
  cases he : f.stack with
  | nil => simp [he] at test
  | cons c cs =>
    rw [he] at fit
    cases st : s.stack with
    | nil => simp [st, Fits] at fit
    | cons v vs =>
      rw [st] at fit
      refine ⟨v, vs, rfl, ?_⟩
      cases src : c.slot with
      | none => simpa [src] using fit.1
      | some i =>
        have a := hs.2 i
        simp only [fit.2.1 i src, Option.getD_some] at a
        have b := fit.1
        simp [src, Info.ok] at a b ⊢
        exact ⟨fun u => u.elim b.1 a.1, (fun u => u.elim b.2.1 a.2.1), fun u => u.elim b.2.2 a.2.2⟩

def hasCall (l : Label) : Bool :=
  l.operands.any fun op => match op with
    | .call .. => true
    | .word _ => false

-- Erase only event-free stack operations and untaken tests. A taken
-- test still emits its interrupt checkpoint with the full input stack.
def visible (e : Event) : Option Event :=
  if hasCall e.label || e.label.event != 0 then some e
  else if ["branchunless", "branchnil"].contains e.label.opcode then
    if e.poll then some {e with label := ⟨"poll",0,[]⟩} else none
  else if !e.poll && ["dup", "pop", "getlocal_WC_0"].contains e.label.opcode then none
  else some e

def project : Log H → Log H
  | .emit e t => match visible e with
    | some v => .emit v (project t)
    | none => project t
  | .limit s => .limit s
  | .stuck s => .stuck s
  | .stop r => .stop r

-- Observe sends (including specialized instructions with call data)
-- and interrupt checkpoints in execution order, on the unprojected log.
-- Keep every terminal constructor and its entire state, including H.
inductive Effect where
  | call (event : Event)
  | poll (stack : List Value)

def effect (e : Event) : Option Effect :=
  if hasCall e.label then some (.call e)
  else if e.poll then some (.poll e.stack)
  else none

def effects : Log H → Trace (State H) (Result H) Effect
  | .emit e t => match effect e with
    | some v => .emit v (effects t)
    | none => effects t
  | .limit s => .limit s
  | .stuck s => .stuck s
  | .stop r => .stop r

private theorem visible_effect (e : Event) : (visible e).bind effect = effect e := by
  by_cases hc : hasCall e.label = true
  · simp [visible,hc]
  cases hp : e.poll <;> simp [visible,hc,hp]
  all_goals repeat' split
  all_goals first | rfl | simp [effect,hc,hp] <;> rfl

theorem effects_project (t : Log H) : effects (project t) = effects t := by
  induction t with
  | emit e rest ih =>
    have eq := visible_effect e
    cases he : visible e with
    | none =>
      simp only [he, Option.bind_none] at eq
      simp only [project,he,ih,effects,← eq]
    | some v =>
      simp only [he, Option.bind_some] at eq
      simp only [project,he,effects,eq,ih]
  | _ => rfl

private theorem emit {a b : Event} {l r : Log H} (head : visible a = visible b)
    (rest : project l = project r) : project (.emit a l) = project (.emit b r) := by
  simp only [project, head, rest]

private def Compatible (p : Pool) (f : Env) (a b : Label) : Prop :=
  ∀ {H : Type} (rt : Runtime H) (s : State H), Holds f s →
    visible (step p rt a s).1 = visible (step p rt b s).1 ∧
    (step p rt a s).2 = (step p rt b s).2

private theorem branch_pair (ok : (topInfo f).nonFalse) :
    Compatible p f ⟨"branchunless",0,[]⟩ ⟨"branchnil",0,[]⟩ := by
  intro H rt s hs
  obtain ⟨v, vs, st, val⟩ := top_ok hs (.inr ok)
  have nf := val.2.1 ok
  rcases s with ⟨stack,ls,self,w⟩
  change stack = _ at st
  subst stack
  cases v with
  | bool b => cases b; contradiction; exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

private def compatible (p : Pool) (f : Env) (a b : Label) : Option (PLift (Compatible p f a b)) :=
  if eq : a = b then some ⟨by subst b; intro H rt s _; exact ⟨rfl, rfl⟩⟩
  else if ok : (topInfo f).nonFalse then
    if h : a = ⟨"branchunless",0,[]⟩ ∧ b = ⟨"branchnil",0,[]⟩ then
      some ⟨by rw [h.1,h.2]; exact branch_pair ok⟩
    else if h : b = ⟨"branchunless",0,[]⟩ ∧ a = ⟨"branchnil",0,[]⟩ then
      some ⟨by
        rw [h.1,h.2]
        intro H rt s hs
        have same := branch_pair (p := p) ok rt s hs
        exact ⟨same.1.symm, same.2.symm⟩⟩
    else none
  else none

def Silent (p : Pool) (g : Graph) (x y : Nat) (f : Env) : Prop :=
  ∀ {H : Type} (rt : Runtime H) (s : State H), Holds f s → ∀ n,
    project (Flow.run g (step p rt) (n+2) (some x) s) =
    project (Flow.run g (step p rt) n (some y) s)

private theorem skipNil {next dst : Nat} (ok : (topInfo f).nonNil)
    (first : g.lookup x = some ⟨⟨"dup",0,[]⟩,[next]⟩)
    (second : g.lookup next = some ⟨⟨"branchnil",0,[]⟩,[dst,y]⟩) :
    Silent p g x y f := by
  intro H rt s hs n
  obtain ⟨v, vs, st, val⟩ := top_ok hs (.inl ok)
  have nn := val.1 ok
  rcases s with ⟨stack,ls,self,w⟩
  change stack = _ at st
  subst stack
  rw [Flow.run, first]
  change project (Flow.run g (step p rt) (n+1) (some next) ⟨v::v::vs,ls,self,w⟩) = _
  rw [Flow.run, second]
  cases v <;> first | contradiction | rfl

-- The value is reloaded from the same slot. The other successor can
-- contain arbitrary effects: this test never takes it, or polls.
private theorem retest {next dst i : Nat} (nn : (f.locals i).nonNil)
    (first : g.lookup x = some ⟨⟨"getlocal_WC_0",0,[.word (i+3)]⟩,[next]⟩)
    (second : g.lookup next = some ⟨⟨"branchnil",0,[]⟩,[dst,y]⟩ ∨
      ((f.locals i).nonFalse ∧ g.lookup next = some ⟨⟨"branchunless",0,[]⟩,[dst,y]⟩)) :
    Silent p g x y f := by
  intro H rt s hs n
  obtain ⟨v,read,ok⟩ := hs.lookup nn
  have notNil := ok.1 nn
  have go : step p rt ⟨"getlocal_WC_0",0,[.word (i+3)]⟩ s =
      (⟨⟨"getlocal_WC_0",0,[.word (i+3)]⟩,s.stack,false⟩,
       .take 0 {s with stack := v :: s.stack}) := by
    have loc : localSlot true (i+3) s = .take 0 {s with stack := v :: s.stack} := by
      simp [localSlot, read]
    exact congrArg (fun act => (Event.mk _ s.stack false, act)) loc
  rw [Flow.run, first]
  simp only [go]
  change project (Flow.run g (step p rt) (n+1) (some next) {s with stack := v::s.stack}) = _
  rcases second with br | ⟨nf,br⟩
  · rw [Flow.run, br]
    cases v <;> first | contradiction | rfl
  · have notFalse := ok.2.1 nf
    rw [Flow.run, br]
    cases v with
    | bool b => cases b <;> first | contradiction | rfl
    | _ => first | contradiction | rfl

private def Discard (g : Graph) (f : Env) (x next : Nat) : Prop :=
  g.lookup x = some ⟨⟨"pop",0,[]⟩,[next]⟩ ∨
      ((topInfo f).nonNil ∧ (topInfo f).nonFalse ∧
       ∃ dst, g.lookup x = some ⟨⟨"branchunless",0,[]⟩,[dst,next]⟩)

private theorem reload {next i : Nat} (ok : f.stack.head?.bind Cell.slot = some i)
    (first : Discard g f x next)
    (second : g.lookup next = some ⟨⟨"getlocal_WC_0",0,[.word (i+3)]⟩,[y]⟩) :
    Silent p g x y f := by
  intro H rt s hs n
  have fit := hs.1
  cases he : f.stack with
  | nil => simp [he] at ok
  | cons c cs =>
    simp [he] at ok
    rw [he] at fit
    rcases s with ⟨_ | ⟨v,vs⟩,ls,self,w⟩
    · contradiction
    have read : ls[i]? = some v := fit.2.1 i ok
    have fall : project (Flow.run g (step p rt) (n+2) (some x) ⟨v::vs,ls,self,w⟩) =
        project (Flow.run g (step p rt) (n+1) (some next) ⟨vs,ls,self,w⟩) := by
      rcases first with pop | ⟨nn,nf,dst,br⟩
      · rw [Flow.run, pop]; rfl
      obtain ⟨u,us,st,info⟩ := top_ok hs (.inl nn)
      change v::vs = u::us at st
      cases st
      have notNil := info.1 nn
      have notFalse := info.2.1 nf
      rw [Flow.run, br]
      cases v with
      | bool b => cases b <;> first | contradiction | rfl
      | _ => first | contradiction | rfl
    rw [fall, Flow.run, second]
    have go : step p rt ⟨"getlocal_WC_0",0,[.word (i+3)]⟩ ⟨vs,ls,self,w⟩ =
        (⟨⟨"getlocal_WC_0",0,[.word (i+3)]⟩,vs,false⟩,.take 0 ⟨v::vs,ls,self,w⟩) := by
      have loc : localSlot true (i+3) (State.mk vs ls self w) = .take 0 ⟨v::vs,ls,self,w⟩ := by
        simp [localSlot, read]
      exact congrArg (fun act => (Event.mk _ vs false, act)) loc
    simp only [go]
    rfl

private def skipReload (p : Pool) (g : Graph) (x next : Nat) (f : Env)
    (first : Discard g f x next) : Option {y : Nat // Silent p g x y f} :=
  match ok : f.stack.head?.bind Cell.slot with
  | some i =>
    match second : g.lookup next with
    | some ⟨⟨"getlocal_WC_0",0,[.word idx]⟩,[y]⟩ =>
      if eq : idx = i+3 then some ⟨y, reload ok first (eq ▸ second)⟩ else none
    | _ => none
  | _ => none

private def skip (p : Pool) (g : Graph) (x : Nat) (f : Env) :
    Option {y : Nat // Silent p g x y f} :=
  match first : g.lookup x with
  | some ⟨⟨"dup",0,[]⟩,[next]⟩ =>
    match second : g.lookup next with
    | some ⟨⟨"branchnil",0,[]⟩,[_,y]⟩ =>
      if ok : (topInfo f).nonNil then some ⟨y, skipNil ok first second⟩ else none
    | _ => none
  | some ⟨⟨"getlocal_WC_0",0,[.word (i+3)]⟩,[next]⟩ =>
    if nn : (f.locals i).nonNil then
      match second : g.lookup next with
      | some ⟨⟨"branchnil",0,[]⟩,[dst,y]⟩ =>
        some ⟨y, retest (dst := dst) nn first (.inl second)⟩
      | some ⟨⟨"branchunless",0,[]⟩,[dst,y]⟩ =>
        if nf : (f.locals i).nonFalse then
          some ⟨y, retest (dst := dst) nn first (.inr ⟨nf,second⟩)⟩
        else none
      | _ => none
    else none
  | some ⟨⟨"pop",0,[]⟩,[next]⟩ => skipReload p g x next f (.inl first)
  | some ⟨⟨"branchunless",0,[]⟩,[dst,next]⟩ =>
    if h : (topInfo f).nonNil ∧ (topInfo f).nonFalse then
      skipReload p g x next f (.inr ⟨h.1,h.2,dst,first⟩)
    else none
  | _ => none

-- Restrict a *common* branch to a single successor only when every
-- normal execution reaching the branch has the same Ruby truth value.
-- A taken branch still polls, and its returning handler can change locals.
def fixedEdge (f : Env) (l : Label) : Option Nat := do
  guard (l.operands.isEmpty && (l.opcode == "branchunless" || l.opcode == "branchif"))
  let i := topInfo f
  guard (i.nonNil || i.nonFalse)
  guard (i.falsy || (i.nonNil && i.nonFalse))
  return if (l.opcode == "branchunless") == i.falsy then 0 else 1

def Feasible (p : Pool) (f : Env) (l : Label) (k : Nat) : Prop :=
  ∃ (H : Type) (rt : Runtime H) (s t : State H),
    Holds f s ∧ (step p rt l s).2 = .take k t

private theorem fixed_truth {i : Info} {v : Value} (fit : i.ok v)
    (known : i.falsy = true ∨ i.nonNil = true ∧ i.nonFalse = true) :
    v.truth = !i.falsy := by
  rcases known with h | ⟨nn,nf⟩
  · simpa [h] using fit.2.2 h
  have pos : v.truth = true := by
    have n := fit.1 nn
    have notFalse := fit.2.1 nf
    cases v with
    | bool b => cases b <;> first | contradiction | rfl
    | _ => first | contradiction | rfl
  cases h : i.falsy with
  | false => exact pos
  | true => exact absurd (fit.2.2 h) (by simp [pos])

theorem fixed_edge {a : Label} {k j : Nat} (can : Feasible p f a k)
    (fixed : fixedEdge f a = some j) : k = j := by
  obtain ⟨H,rt,s,t,hs,go⟩ := can
  rcases a with ⟨op,e,ops⟩
  simp [fixedEdge,guard,Option.bind_eq_some_iff] at fixed
  obtain ⟨⟨rfl,kind⟩,known,definite,rfl⟩ := fixed
  obtain ⟨v,vs,top,fit⟩ := top_ok hs (by grind)
  have truth := fixed_truth fit (by grind)
  rcases (show op = "branchunless" ∨ op = "branchif" by grind) with rfl | rfl <;>
    cases h : (topInfo f).falsy <;>
    simp [step,advance,top,branch,truth,h,applyEffect] at go ⊢
  all_goals first | exact go.1.symm | split at go <;> cases go <;> rfl

-- Independent fuel on both sides prevents a shared limit from hiding a
-- longer path. Success requires checking every feasible successor pair.
def ValidFor (keep : Bool) (p : Pool) (g h : Graph) (depth : Nat) (f : Env) (x y : Nat) : Prop :=
  ∀ {H : Type} (rt : Runtime H), Environment keep p rt → ∀ (s : State H), Holds f s →
    ∀ n m, 2*depth < n → 2*depth < m →
    project (Flow.run g (step p rt) n (some x) s) =
    project (Flow.run h (step p rt) m (some y) s)

abbrev Valid := ValidFor false

variable {d : Nat} {keep : Bool}

private theorem leftSkip {z : Nat} (sl : Silent p g x z f)
    (rest : ValidFor keep p g h d f z y) : ValidFor keep p g h (d+1) f x y := by
  intro H rt alloc s hs n m hn hm
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [sl rt s hs k]
  exact rest rt alloc s hs k m (by omega) (by omega)

private theorem rightSkip {z : Nat} (sl : Silent p h y z f)
    (rest : ValidFor keep p g h d f x z) : ValidFor keep p g h (d+1) f x y := by
  intro H rt alloc s hs n m hn hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  rw [sl rt s hs k]
  exact rest rt alloc s hs n k (by omega) (by omega)

private theorem synced {a b : Label} {xs ys : List Nat}
    (first : g.lookup x = some ⟨a,xs⟩) (second : h.lookup y = some ⟨b,ys⟩)
    (c : Compatible p f a b) (transfer : Propagate keep p a f)
    (next : ∀ k : Nat, Feasible p f a k →
      Option.Rel (ValidFor keep p g h d (transfer.val k)) xs[k]? ys[k]?) :
    ValidFor keep p g h (d+1) f x y := by
  intro H rt alloc s hs n m hn hm
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨vis, same⟩ := c rt s hs
      conv => lhs; rw [Flow.run, first]
      conv => rhs; rw [Flow.run, second]
      cases ha : step p rt a s with
      | mk ea act =>
        cases hb : step p rt b s with
        | mk eb act' =>
          simp only [ha,hb] at vis same
          subst act'
          simp only [ha,hb]
          apply emit vis
          cases act with
          | stop => rfl
          | take k t =>
            have ht := transfer.property rt s t k alloc hs (congrArg Prod.snd ha)
            have edge := next k ⟨H,rt,s,t,hs,congrArg Prod.snd ha⟩
            simp only
            generalize hx : xs[k]? = u
            generalize hy : ys[k]? = v
            rw [hx,hy] at edge
            cases edge with
            | none => cases n <;> cases m <;> first | omega | rfl
            | some ok => exact ok rt alloc t ht n m (by omega) (by omega)


private def mark (trace : Option (Path keep p f)) (x y : Nat) (op : Label)
    (how : String) (tail : List (Finding keep p)) : List (Finding keep p) := Id.run do
  let some path := trace | return tail
  if let ⟨"getlocal_WC_0",_,[.word i]⟩ := op then
    if known : (f.locals (i-3)).nonNil then
      return ⟨path.steps,x,y,how,.local (i-3),f.locals (i-3),fun rt law s seen =>
        (path.holds rt law s seen).lookup known⟩ :: tail
  if op.opcode == "pop" then
    if slot : (f.stack.head?.bind Cell.slot).isSome then
      return ⟨path.steps,x,y,how,.alias,{},by
        intro H rt law s seen
        have fit := (path.holds rt law s seen).1
        obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp slot
        cases cells : f.stack with
        | nil => simp [cells] at hi
        | cons c cs =>
          simp [cells] at hi
          rw [cells] at fit
          cases actual : s.stack with
          | nil => simp [actual,Fits] at fit
          | cons v vs =>
            rw [actual] at fit
            exact ⟨v,vs,i,actual,fit.2.1 i hi⟩⟩ :: tail
  if ok : (topInfo f).nonNil ∨ (topInfo f).nonFalse then
    return ⟨path.steps,x,y,how,.top,topInfo f,fun rt law s seen =>
      top_ok (path.holds rt law s seen) ok⟩ :: tail
  return tail

abbrev Checked (keep : Bool) (p : Pool) (g h : Graph) (d : Nat) (f : Env) (x y : Nat) :=
  {_remaining : Summary keep p // ValidFor keep p g h d f x y}

private def fetch (g : Graph) (x : Nat) : Option {u : Node // g.lookup x = some u} :=
  match g.lookup x with
  | some u => some ⟨u, rfl⟩
  | none => none

-- Depth bounds the native recursion stack. The independent work budget
-- bounds path splitting at diamonds. Both are consumed, never assumed.
def inspect (keep : Bool) (p : Pool) (g h : Graph) :
    (d : Nat) → Nat → (f : Env) → (x y : Nat) → Option (Path keep p f) →
    Option (Checked keep p g h d f x y)
  | 0, _, _, _, _, _ | _+1, 0, _, _, _, _ => none
  | d+1, gas+1, f, x, y, trace => do
    let ⟨⟨a,xs⟩,gx⟩ ← fetch g x
    let ⟨⟨b,ys⟩,hy⟩ ← fetch h y
    if let some eq := compatible p f a b then
      let tr := propagate p f keep a
      let follow (k : Nat) : Option (Path keep p (tr.val k)) := trace.map (fun t => t.advance x y a b tr k)
      match xs, ys with
      | [], [] =>
        return ⟨⟨gas,[]⟩, synced gx hy eq.down tr (d := d) (by
          intro k _; simp)⟩
      | [i], [j] =>
        let tail ← inspect keep p g h d gas (tr.val 0) i j (follow 0)
        return ⟨tail.val, synced gx hy eq.down tr (d := d) (by
          intro k _; cases k
          · exact .some tail.property
          · simp)⟩
      | [i,u], [j,v] =>
        if fixed : fixedEdge f a = some 0 then
          let tail ← inspect keep p g h d gas (tr.val 0) i j (follow 0)
          return ⟨⟨tail.val.left,mark trace x y a "taken-only" tail.val.facts⟩,
            synced gx hy eq.down tr (d := d) (by
              intro k can; rw [fixed_edge can fixed]; exact .some tail.property)⟩
        if fixed : fixedEdge f a = some 1 then
          let tail ← inspect keep p g h d gas (tr.val 1) u v (follow 1)
          return ⟨⟨tail.val.left,mark trace x y a "fall-through-only" tail.val.facts⟩,
            synced gx hy eq.down tr (d := d) (by
              intro k can; rw [fixed_edge can fixed]; exact .some tail.property)⟩
        let taken ← inspect keep p g h d gas (tr.val 0) i j (follow 0)
        let fall ← inspect keep p g h d taken.val.left (tr.val 1) u v (follow 1)
        let notes := taken.val.facts ++ fall.val.facts
        let all := if a = b then notes else mark trace x y a "branch" notes
        return ⟨⟨fall.val.left,all⟩, synced gx hy eq.down tr (d := d) (by
          intro k _
          match k with
          | 0 => exact .some taken.property
          | 1 => exact .some fall.property
          | n+2 => simp)⟩
      | _, _ => none
    else if let some sl := skip p g x f then
      let tail ← inspect keep p g h d gas f sl.val y (trace.map (·.skip x y a true))
      let notes := mark trace x y a "before" tail.val.facts
      return ⟨⟨tail.val.left,notes⟩, leftSkip sl.property tail.property⟩
    else
      let sl ← skip p h y f
      let tail ← inspect keep p g h d gas f x sl.val (trace.map (·.skip x y b false))
      let notes := mark trace x y b "after" tail.val.facts
      return ⟨⟨tail.val.left,notes⟩, rightSkip sl.property tail.property⟩

def walk (p : Pool) (g h : Graph) (d gas : Nat) (f : Env) (x y : Nat) :=
  inspect false p g h d gas f x y none

end Flow.GuardFlow
