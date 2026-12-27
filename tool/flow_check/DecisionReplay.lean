import BodyReads

/-! A checked path may consume the first copy of a receiver in a
    branch and read it again on a live arm. The replay has to start
    in the post-state of the first evaluation, including any memoized
    result. No replay is promised for nil or after another effect. -/
namespace Site.Exec.Decision
open Flow Flow.Machine

variable {H : Type} {p : Pool} {vm : Runtime H} {log hist : History} {s t : State H}
  {args : List String} {g : Input} {a : Body} {d : Cut}

def StableReads (p : Pool) (vm : Runtime H) (g : Input) :=
  ∀ r, g.unrestricted = some r → Replay.Stable p vm r.base ∧ Replay.Clean p vm 0 r.calls

def Cut.rules (p : Pool) (vm : Runtime H) (d : Cut) :=
  d.requires p vm ∧ (∀ q, d.gate.repeated = some q → Replay.Rules p vm q) ∧ StableReads p vm d.gate

def Cut.readSlot (d : Cut) : Option (Reads.Change × Nat) := do
  let q ← d.gate.repeated
  return (q,← Replay.contextSlot q)

def Cut.Ready (p : Pool) (vm : Runtime H) (s : State H) (d : Cut) :=
  d.rules p vm ∧ ∀ q n, d.readSlot = some (q,n) →
    ∀ v, s.locals[n]? = some v → Replay.Accept (Replay.contextPost q) v

theorem Cut.read (ready : d.Ready p vm s) (q : Reads.Change) (hit : d.gate.repeated = some q) :
    Replay.Ready p vm q s := by
  refine ⟨ready.1.2.1 q hit,?_⟩
  intro n slot
  exact ready.2 q n (by simp [readSlot,hit,slot])

def Replays (g : Input) (p : Pool) (vm : Runtime H) (s : State H) (v : Value) (log : History) :=
  g.canReplay → v ≠ .nil → along p vm g.extra (.live s log) = .live (put s v) log

theorem input (ok : g.legal args p a) (law : g.requires p vm)
    (ready : ∀ q, g.repeated = some q → Replay.Ready p vm q s) (stable : StableReads p vm g)
    (exec : along p vm g.code (.live s log) = .live t hist) :
    (g = .any ∧ t.stack = []) ∨ ∃ w xs, t.stack = w :: xs ∧ classify w ∈ g.cases ∧
      Replays g p vm {t with stack := xs} w hist := by
  cases g with
  | any =>
    cases h : t.stack with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons w xs =>
      refine .inr ⟨w,xs,rfl,?_,by simp [Replays,Input.canReplay,Input.extra]⟩
      cases w <;> simp [classify,Input.cases,all]
  | load q =>
    obtain ⟨w,xs,h⟩ := Load.operand (q := q) exec
    refine .inr ⟨w,xs,h,?_,by simp [Replays,Input.canReplay,Input.extra]⟩
    cases w <;> simp [classify,Input.cases,all]
  | boolean src =>
    have name : src.named p := (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨b,xs,h⟩ := Answer.exact name law exec
    refine .inr ⟨.bool b,xs,h,?_,by simp [Replays,Input.canReplay,Input.extra]⟩
    cases b <;> simp [classify,Input.cases]
  | reread q names =>
    obtain ⟨u,w,prop,rfl,rfl,repeatable⟩ := Replay.replay (ready q rfl) exec
    refine .inr ⟨w,u.stack,rfl,shape prop,?_⟩
    exact fun _ => repeatable
  | stable r names =>
    obtain ⟨src,clean⟩ := stable r rfl
    obtain ⟨v,rfl,rfl,back⟩ := Replay.same_read src clean exec
    refine .inr ⟨v,s.stack,rfl,?_,fun _ _ => back⟩
    cases v <;> simp [classify,Input.cases,all]
  | call l name post =>
    simp only [Input.legal,Predicate.Source.permitted,Bool.and_eq_true] at ok
    simp only [Input.code,along,List.foldl_cons,List.foldl_nil] at exec
    cases go : (step p vm l s).2 with
    | stop => simp [scalar,go] at exec
    | take k state =>
      have zero := Pred.first ok.2 go
      subst k
      obtain ⟨w,xs,stk,known⟩ := law s state go
      simp [scalar,go] at exec
      obtain ⟨rfl,rfl⟩ := exec
      exact .inr ⟨w,xs,stk,shape known,by simp [Replays,Input.canReplay,Input.extra]⟩

end Site.Exec.Decision
