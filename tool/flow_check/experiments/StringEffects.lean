import experiments.Observation

/-! Development experiment only. A String literal's bytes do not determine
    whether evaluating it reuses a reference, or how mutation behaves.
    Dispatch of an explicit to_s is a separate, runtime obligation. -/
namespace StringEffects
open Flow Flow.Machine Observation

inductive Mode where
  | mutable | chilled | frozen
  deriving DecidableEq, Repr

def Mode.op : Mode → String
  | .mutable => "dupstring"
  | .chilled => "dupchilledstring"
  | .frozen => "putobject"

inductive Append where
  | ok | warn | frozenError
  deriving DecidableEq, Repr

def frozen (m : Mode) : Bool := decide (m = .frozen)

-- First append, with deprecated warnings enabled and no user warning hook.
def append : Mode → Append
  | .mutable => .ok
  | .chilled => .warn
  | .frozen => .frozenError

-- Slot 1 holds the frozen pool object. Fresh ids start at 2 in this
-- single-literal fragment. H includes all effects outside this string heap.
structure World (H : Type) where
  external : H
  fresh : Nat := 0
  copies : Nat → Option (IBF.Literal × Mode) := fun _ => none

variable {H : Type}
abbrev Frame (H : Type) := State (World H)

def addr (m : Mode) (n : Nat) := if m = .frozen then 1 else n+2

def allocate (m : Mode) (str : IBF.Literal) (w : World H) : World H :=
  if m = .frozen then w else
    {w with fresh := w.fresh + 1,
            copies := fun i => if i = w.fresh+2 then some (str,m) else w.copies i}

def push (m : Mode) (str : IBF.Literal) (s : Frame H) : Frame H :=
  {s with stack := .ref (addr m s.world.fresh) :: s.stack, world := allocate m str s.world}

-- Evaluate the same site twice, retaining the first result.
def reused (m : Mode) (str : IBF.Literal) (w : World H) :=
  addr m w.fresh = addr m (allocate m str w).fresh

theorem reuse_iff (m : Mode) (str : IBF.Literal) (w : World H) :
    reused m str w ↔ m = .frozen := by
  cases m <;> simp [reused, addr, allocate]

theorem observations (m n : Mode) (str : IBF.Literal) (w : World H) :
    ((reused m str w ↔ reused n str w) ∧ frozen m = frozen n ∧ append m = append n) ↔ m = n := by
  rw [reuse_iff, reuse_iff]
  cases m <;> cases n <;> simp [append]

-- Resolving to the core implementation for an exact String returns the
-- receiver itself. User methods and the following call may raise or write.
inductive Dispatch (H : Type) where
  | stringToS
  | other (result : Except (Result (World H)) (Frame H))

structure Context (H : Type) where
  resolve : IBF.Literal → Frame H → Dispatch H
  poll : Frame H → Except (Result (World H)) (Frame H)

def invoke (ctx : Context H) (name : IBF.Literal) (s : Frame H) :=
  match ctx.resolve name s with
  | .stringToS => Except.ok s
  | .other out => out

def runtime (ctx : Context H) : Runtime (World H) where
  interrupt := ctx.poll
  primitive := fun p l s =>
    match l.opcode, l.operands with
    | "dupstring", [.word i] | "dupchilledstring", [.word i] =>
      match p[i]? with
      | some v => .ok (push (if l.opcode == "dupstring" then .mutable else .chilled) v s)
      | none => .error .invalid
    | "opt_send_without_block", [.call (i+1) 16 0 []] =>
      match p[i]? with
      | some name => invoke ctx name s
      | none => .error .invalid
    | _, _ => .error .invalid

def toS : IBF.Literal := ⟨84,#[2,1],"to_s".toUTF8⟩

structure Plan where
  mode : Mode
  str : IBF.Literal
  guarded : Bool
  follow : Option IBF.Literal

def load (m : Mode) : Label := ⟨m.op,0,[.word 1]⟩
def send (mid : Nat) : Label := ⟨"opt_send_without_block",0,[.call mid 16 0 []]⟩
def leave : Node := ⟨⟨"leave",0,[]⟩,[]⟩

def tail (pc mid : Nat) (name : Option IBF.Literal) : Graph :=
  match name with
  | none => [(pc,leave)]
  | some _ => [(pc,⟨send mid,[pc+2]⟩),(pc+2,leave)]

def before (a : Plan) : Graph :=
  (0,⟨load a.mode,[2]⟩) ::
  if a.guarded then
    (2,⟨⟨"dup",0,[]⟩,[3]⟩) :: (3,⟨⟨"branchnil",0,[]⟩,[7,5]⟩) ::
    (5,⟨send 3,[7]⟩) :: tail 7 4 a.follow
  else (2,⟨send 3,[4]⟩) :: tail 4 4 a.follow

def after (a : Plan) : Graph := (0,⟨load a.mode,[2]⟩) :: tail 2 3 a.follow

-- Exact literal comparison includes its tag, bytes, encoding and coderange.
-- Reject encodings that refer to other, unchecked pool objects.
def validString (v : IBF.Literal) : Bool :=
  v.tag == 69 && (v.fields[0]?.any (· ≤ 12))

def follows (p : Pool) (i : Nat) : Option IBF.Literal → Bool
  | none => true
  | some name => name.tag == 84 && name.fields == #[2,1] && decide (p[i]? = some name)

def original (a : Plan) (p : Pool) :=
  validString a.str && decide (p[1]? = some a.str) && decide (p[2]? = some toS) && follows p 3 a.follow

def replacement (a : Plan) (p : Pool) :=
  decide (p[1]? = some a.str) && follows p 2 a.follow

def candidate (a : Plan) (left right : IBF.Input) :=
  fits left (before a) (original a) && fits right (after a) (replacement a)

private theorem loaded (m : Mode) (p : Pool) (ctx : Context H) (s : Frame H)
    (v : IBF.Literal) (str : validString v) (atSlot : p[1]? = some v) :
    advance p (runtime ctx) (load m) s = (false, .take 0 (push m v s)) := by
  have ht : v.tag = 69 := by simpa [validString] using (Bool.and_eq_true_iff.mp str).1
  cases m with
  | frozen => simp [advance,load,Mode.op,literal,atSlot,ht,push,addr,allocate]
  | mutable | chilled => simp [advance,load,Mode.op,runtime,atSlot] <;> rfl

private theorem suffix {p q : Pool} {ctx : Context H} {g h : Graph} {x y : Nat}
    (name : IBF.Literal) (lp : p[3]? = some name) (rq : q[2]? = some name)
    (one : g.lookup x = some ⟨send 4,[x+2]⟩)
    (two : h.lookup y = some ⟨send 3,[y+2]⟩)
    (end1 : g.lookup (x+2) = some leave) (end2 : h.lookup (y+2) = some leave)
    (s : Frame H) (n m : Nat) :
    observe (Flow.run g (step p (runtime ctx)) (n+2) (some x) s) =
    observe (Flow.run h (step q (runtime ctx)) (m+2) (some y) s) := by
  have same : advance p (runtime ctx) (send 4) s = advance q (runtime ctx) (send 3) s := by
    simp [advance,send,runtime,lp,rq]
  conv => lhs; rw [Flow.run,one]
  conv => rhs; rw [Flow.run,two]
  simp only [step,same,Observation.observe]
  cases move : (advance q (runtime ctx) (send 3) s).2 with
  | stop => rfl
  | take k t =>
    cases k with
    | succ k => rfl
    | zero =>
      have finish : Flow.run g (step p (runtime ctx)) (n+1) (some (x+2)) t =
          Flow.run h (step q (runtime ctx)) (m+1) (some (y+2)) t := by
        conv => lhs; rw [Flow.run,end1]
        conv => rhs; rw [Flow.run,end2]
        rcases t with ⟨_ | ⟨v,_ | vs⟩,ls,self,w⟩ <;> rfl
      simp only [List.getElem?_cons_zero,finish]

theorem runs {a : Plan} {p q : Pool} (l : original a p) (r : replacement a q)
    (ctx : Context H) (s : Frame H)
    (native : ctx.resolve toS (push a.mode a.str s) = .stringToS) (fuel : Nat) :
    observe (Flow.run (before a) (step p (runtime ctx)) (fuel+6) (some 0) s) =
    observe (Flow.run (after a) (step q (runtime ctx)) (fuel+6) (some 0) s) := by
  simp only [original,replacement,Bool.and_eq_true,decide_eq_true_eq] at l r
  obtain ⟨⟨⟨str,src⟩,method⟩,fl⟩ := l
  obtain ⟨dst,fr⟩ := r
  let t := push a.mode a.str s
  have call : advance p (runtime ctx) (send 3) t = (false, .take 0 t) := by
    apply advance_send _ _ _ _ _ (by rfl)
    simp [runtime,send,method,invoke,native,t]
  rw [next 2 (loaded _ _ _ s _ str src) rfl, next 2 (loaded _ _ _ s _ str dst) rfl]
  have finish : ∀ n,
      observe (Flow.run (before a) (step p (runtime ctx)) (n+2)
        (some (if a.guarded then 7 else 4)) t) =
      observe (Flow.run (after a) (step q (runtime ctx)) (fuel+5) (some 2) t) := by
    intro n
    rcases a with ⟨m,v,b,_ | name⟩
    · cases b <;> rfl
    · simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at fl fr
      cases b <;> exact suffix name fl.2 fr.2 rfl rfl rfl rfl t n (fuel+3)
  rcases a with ⟨m,v,b,f⟩
  cases b with
  | false =>
    rw [next 4 call rfl]
    exact finish (fuel+2)
  | true =>
    have skip :
        observe (Flow.run (before ⟨m,v,true,f⟩) (step p (runtime ctx)) (fuel+5) (some 2) t) =
        observe (Flow.run (before ⟨m,v,true,f⟩) (step p (runtime ctx)) (fuel+3) (some 5) t) := by
      rfl
    rw [skip,next 7 call rfl]
    exact finish fuel

theorem conditional {left right : IBF.Input} {a : Plan} (ok : candidate a left right) :
    ∃ p q x y xs ys, IBF.decode left = .ok p ∧ IBF.decode right = .ok q ∧
      p.records = [x] ∧ q.records = [y] ∧ Linear.Program x xs ∧ Linear.Program y ys ∧
      original a p.literals = true ∧ replacement a q.literals = true ∧
      ∀ {H : Type} (ctx : Context H) (s : Frame H),
        ctx.resolve toS (push a.mode a.str s) = .stringToS → ∀ fuel,
          observe (Linear.execute xs (step p.literals (runtime ctx)) (fuel+6) (some 0) s) =
          observe (Linear.execute ys (step q.literals (runtime ctx)) (fuel+6) (some 0) s) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,x,xs,dl,rl,leftOk,px,lx⟩ := program l
  obtain ⟨q,y,ys,dr,rr,rightOk,py,ly⟩ := program r
  refine ⟨p,q,x,y,xs,ys,dl,dr,rl,rr,px,py,leftOk,rightOk,?_⟩
  intro H ctx s native fuel
  rw [Linear.simulation lx, Linear.simulation ly]
  exact runs leftOk rightOk ctx s native fuel

-- Guess a witness from the first body, then check both complete bodies.
-- No cop, Ruby AST or Ruby-side classification is used by the proof.
private def guess (left : IBF.Input) : Option Plan := do
  let .ok ⟨pool,[x]⟩ := IBF.parse {} left | none
  let str ← pool.literals[1]?
  let g ← Linear.graph x
  let first ← g.lookup 0
  let mode ← [Mode.mutable,.chilled,.frozen].find? (fun m => decide (first.label = load m))
  let guarded := (← g.lookup 2).label.opcode == "dup"
  let follow := (← g.lookup (if guarded then 7 else 4)).label.opcode != "leave"
  let name ← if follow then do pure (some (← pool.literals[3]?)) else pure none
  return ⟨mode,str,guarded,name⟩

def findPlan (left right : IBF.Input) :=
  (guess left).filter (fun a => candidate a left right)

theorem checked {left right : IBF.Input} {a : Plan} (ok : findPlan left right = some a) :
    candidate a left right := by
  exact (Option.filter_eq_some_iff.mp ok).2

-- A diagnostic about the return producer on a successful straight-line
-- execution. It does not certify any conversions leading up to the return.
private def producing (p : Pool) (op : Label) : Option Mode := do
  let [.word i] := op.operands | none
  if op.opcode == "concatstrings" then return .mutable
  let v ← p[i]?
  guard (validString v)
  [Mode.mutable,.chilled,.frozen].find? (fun m => op.opcode == m.op)

def output (input : IBF.Input) : Option Mode := do
  let .ok ⟨pool,[x]⟩ := IBF.parse {} input | none
  guard (Images.supported x)
  let last :: ops := (← Linear.decode x).reverse | none
  guard (last.name == "leave")
  guard (ops.all (fun op => match op.args with
    | .relative _ | .exit => false
    | _ => true))
  let result ← match ops with
    | st :: dup :: op :: _ =>
      pure (if st.name == "setlocal_WC_0" && dup.name == "dup" then op else st)
    | _ => ops.head?
  producing pool.literals result.label

-- A mode mismatch can refute the conjunction of identical reuse and
-- append behaviour, even if the actual bytes would be equal.
theorem different {x y : IBF.Input} {l r : Mode}
    (left : output x = some l) (right : output y = some r) (diff : output x ≠ output y)
    (v : IBF.Literal) (w : World H) :
    ¬ ((reused l v w ↔ reused r v w) ∧ frozen l = frozen r ∧ append l = append r) := by
  rw [observations]
  intro eq
  exact diff (left.trans (eq ▸ right.symm))

def describe : Option Mode → String
  | some .frozen => "frozen"
  | some .mutable => "mutable"
  | some .chilled => "chilled"
  | none => "-"

-- MRI vm_objtostring bypasses method lookup for T_STRING (including
-- subclasses). rb_obj_as_string_result returns a T_STRING unchanged.
-- Keep arbitrary effects for every other case, including explicit sends.
def interpolation {W : Type} (base : Runtime W) (isString : W → Value → Bool) : Runtime W :=
  {base with primitive := fun p l s =>
    match l.opcode, l.operands, s.stack with
    | "objtostring", [.call _ 20 0 []], v :: _ =>
      if isString s.world v then .ok s else base.primitive p l s
    | "anytostring", [], v :: _ :: vs =>
      if isString s.world v then .ok {s with stack := v :: vs} else base.primitive p l s
    | _, _, _ => base.primitive p l s}

-- A local proof about the conversion only. The following concatstrings
-- can still allocate, change encoding or raise an exception.
theorem string_coercion {W : Type} {g : Graph} {i j k dst mid : Nat}
    (p : Pool) (base : Runtime W) (isString : W → Value → Bool)
    (s : State W) (v : Value) (known : isString s.world v)
    (d : g.lookup i = some ⟨⟨"dup",0,[]⟩,[j]⟩)
    (convert : g.lookup j = some ⟨⟨"objtostring",0,[.call mid 20 0 []]⟩,[k]⟩)
    (check : g.lookup k = some ⟨⟨"anytostring",0,[]⟩,[dst]⟩) (fuel : Nat) :
    let t := {s with stack := v :: s.stack}
    let run := step p (interpolation base isString)
    observe (Flow.run g run (fuel+3) (some i) t) =
      observe (Flow.run g run fuel (some dst) t) := by
  let rt := interpolation base isString
  let t := {s with stack := v :: s.stack}
  let u := {s with stack := v :: v :: s.stack}
  have dup : advance p rt ⟨"dup",0,[]⟩ t = (false, .take 0 u) := rfl
  have obj : advance p rt ⟨"objtostring",0,[.call mid 20 0 []]⟩ u = (false, .take 0 u) := by
    apply advance_send _ _ _ _ _ (by rfl)
    simp [rt,interpolation,u,known]
  have any : advance p rt ⟨"anytostring",0,[]⟩ u = (false, .take 0 t) := by
    simp [advance,rt,interpolation,u,t,known]
    rfl
  exact (next j dup d).trans ((next k obj convert).trans (next dst any check))

end StringEffects

open StringEffects Observation

def main (args : List String) : IO Unit := do
  for dir in args do
    for line in ← IO.FS.lines (dir ++ "/pairs") do
      let [left, right] := line.splitOn " " | throw <| IO.userError "pair"
      let x ← input (dir ++ "/" ++ left)
      let y ← input (dir ++ "/" ++ right)
      let result := if (findPlan x y).isSome then "conditional" else "-"
      IO.println s!"{result} {describe (output x)} {describe (output y)}"
