import BodyPlan

/-! Matching leave instructions stop even on an invalid stack. Their
    physical successors need not correspond. At return the *next* PCs
    still select the handlers for a possible interrupt. -/
namespace Site.Exec.Terminal
open Flow Flow.Machine
variable {H : Type} {p : Pool} {rt : Services H} {a b : Body} {r : Links}
  {allow : Label → Bool} {x y event : Nat}

def op (pc e : Nat) := Op.mk (plain "leave" e) pc none

def check (a b : Body) (r : Links) (x y e : Nat) :=
  decide (fetch a x = some (op x e) ∧ fetch b y = some (op y e)) &&
    rowCheck r (active a (x+1)) (active b (y+1))

private theorem stopped (s : State H) :
    ∃ e, (step p rt.vm (plain "leave" event) s).2 = .stop e := by
  cases stk : s.stack with
  | nil => simp [step,advance,plain,stk]
  | cons v tail => cases tail <;> simp [step,advance,plain,stk]

theorem sound (ok : check a b r x y event) (pass : allow (plain "leave" event))
    (s : State H) (log : History) : Hop p rt a b r allow x y s log := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨l,k⟩,rows⟩ := ok
  obtain ⟨_,stop⟩ := stopped (p := p) (rt := rt) (event := event) s
  refine ⟨1,1,_,_,by decide,by decide,.cons l pass .nil,.cons k pass .nil,?_⟩
  simp only [tick,l,k,op,stop,action]
  exact .finish (rows_ok rows) _ _

end Site.Exec.Terminal
