import GuardIBF

/-! Shared evidence for conditional, development-only checks. -/
namespace Observation
open Flow Flow.Machine

-- The restricted observation intentionally omits call events. If a call
-- is traced, raises, mutates the world, or invokes a user conversion with
-- effects, the caller cannot assume the corresponding postcondition.
variable {H : Type}
def observe : Log H → Trace (State H) (Result H) (List Value)
  | .emit e t => if e.poll then .emit e.stack (observe t) else observe t
  | .limit s => .limit s
  | .stuck s => .stuck s
  | .stop r => .stop r

theorem advance_send (p : Pool) (rt : Runtime H) (l : Label) (s t : State H)
    (send : GuardFlow.hasCall l) (ok : rt.primitive p l s = .ok t) :
    advance p rt l s = (false, .take 0 t) := by
  unfold advance
  split <;> first | (rw [ok]; rfl) | (rename_i _ args; simp [GuardFlow.hasCall,args] at send)

theorem next {g : Graph} {pool : Pool} {rt : Runtime H} {pc n : Nat}
    {l : Label} {s t : State H} (dst : Nat)
    (ok : advance pool rt l s = (false, .take 0 t))
    (here : g.lookup pc = some ⟨l,[dst]⟩) :
    observe (Flow.run g (step pool rt) (n+1) (some pc) s) =
    observe (Flow.run g (step pool rt) n (some dst) t) := by
  rw [Flow.run, here]
  simp only [step,ok]
  rfl


def symbol (p : Pool) (idx : Nat) (name : String) : Bool :=
  decide (p[idx]? = some ⟨84, #[2,1], name.toUTF8⟩)

def fits (input : IBF.Input) (g : Graph) (check : Pool → Bool) : Bool :=
  match IBF.parse {} input with
  | .ok ⟨pool,[x]⟩ =>
    check pool.literals && Images.supported x && wellFormed g && decide (Linear.graph x = some g)
  | _ => false

theorem program {input : IBF.Input} {g : Graph} {check : Pool → Bool}
    (ok : fits input g check = true) :
    ∃ a x xs, IBF.decode input = .ok a ∧ a.records = [x] ∧ check a.literals = true ∧
      Linear.Program x xs ∧ ∀ pc, g.lookup pc = Linear.atWord xs pc := by
  unfold fits at ok
  split at ok
  · rename_i pool x parsed
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨checked, _⟩, well⟩, graph⟩ := ok
    obtain ⟨xs,px,lookup⟩ := Linear.program graph (shape.mp well)
    obtain ⟨a,_,_,norm,enc,_⟩ := IBF.parse_spec parsed
    have recs := congrArg IBF.Image.records norm
    have lits := congrArg (fun i : IBF.Image => i.pool.literals) norm
    change a.literals = pool.literals at lits
    exact ⟨a,x,xs,IBF.roundtrip.mp enc,recs,lits.symm ▸ checked,px,lookup⟩
  · contradiction

def input (path : String) : IO IBF.Input := do
  let some stamp := (path.splitOn ".").getLast?.bind String.toNat? | throw <| IO.userError "stamp"
  return ⟨← IO.FS.readBinFile path, stamp⟩

end Observation
