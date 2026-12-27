import experiments.HandlerCheck

namespace HandlerTests
open Handlers HandlerProbe Flow.Machine Contexts

def handler : Rescue := ⟨3,.named "ArgumentError",28⟩
def cleanup : Ensure := ⟨4,23⟩
def both : Shape := ⟨some handler,some cleanup⟩
def saved : Ticket := ⟨1,⟨⟨5,22,some 3⟩,⟨0,0,21,4⟩,none⟩,both,36,33⟩
def direct : Ticket := ⟨1,⟨⟨4,22,none⟩,⟨0,0,21,3⟩,none⟩,both,30,29⟩

#guard Filter.standard ≠ Filter.named "StandardError"
#guard accepts .standard ["NoMethodError"]
#guard !accepts .standard ["Interrupt:gate"]
#guard table both 36 = #[3,3,0,36,37,0,0,7,36,37,0,0,4,5,0,37,42,1]
#guard pick both 36 0 = none
#guard pick both 36 1 = some ⟨.recover handler,0,36,37,0⟩
#guard pick both 36 36 = some ⟨.recover handler,0,36,37,0⟩
#guard pick both 36 37 = some ⟨.cleanup cleanup,0,37,42,1⟩
#guard pick both 36 38 = none
#guard pick both 36 42 = none
#guard pick ⟨some handler,none⟩ 36 37 = none

-- Discharge both message and factory obligations in the probe itself,
-- including the effect preceding failure of both conversion methods.
theorem prepared (g : Branches.Gate) (test : String) (p : Composition.Plan) (w : World) :
    Composition.ReadyAt (ops g test) p w := by
  by_cases fail : test = "convert"
  · subst test
    intro cls u _
    refine ⟨.exit ["RuntimeError:conversion"] (u.note "convert"), ⟨?_,rfl⟩,?_⟩
    · exact .failed _ _
    · intro _ _ h; contradiction
  · apply Composition.ready_of_string
    intro cls u _
    refine ⟨[],[],rfl,rfl,?_,?_,rfl,?_⟩
    · simp [ops,convert,fail]
    · simp [ops,convert,fail]
    · intro msg t _
      exact ⟨rfl,fun _ _ _ => rfl⟩

theorem probe_agreement (t : Ticket) (test inject : String)
    (nf : input test ≠ .bool false) (ok : t.plan.gate.saved ≠ none ∨ input test ≠ .nil)
    (l : 0 < t.left) (r : 0 < t.right) :
    predict t test inject false = predict t test inject true := by
  let e := env t.plan.gate test inject
  have read : e.runtime.read t.plan.gate.slot {} = input test := by
    simp [e,env,Branches.Env.runtime,ops]
  have ready : Branches.Requires e t.plan {} := by
    refine ⟨read ▸ nf,?_,fun _ u _ p _ => prepared t.plan.gate test p u⟩
    intro direct nil
    rw [read] at nil
    exact False.elim (ok.elim (· direct) (· nil))
  obtain ⟨out,a,b⟩ := composed (callbacks test inject) e t.plan t.shape {} ready l (Nat.le_refl _) r (Nat.le_refl _)
  change run _ _ (t.program false) (t.program false).stop _ = _ at a
  change run _ _ (t.program true) (t.program true).stop _ = _ at b
  unfold predict
  dsimp only
  rw [a,b]

#guard predict saved "yes" "none" false =
  ["predicate","rescue","recover ArgumentError","rescue-leave 42","cleanup -","method-leave 42","return 42"]
#guard predict saved "both" "none" true =
  ["predicate","rescue","recover ArgumentError","rescue-pop","ensure",
   "cleanup RuntimeError:recover/ArgumentError","ensure-pop","method-pop",
   "raise RuntimeError:cleanup/RuntimeError:recover/ArgumentError"]
#guard predict saved "recover" "rescue-pop" false =
  ["predicate","rescue","recover ArgumentError","rescue-pop","rescue-pop","ensure",
   "cleanup Interrupt:rescue-pop/ArgumentError","ensure-pop","method-pop",
   "raise Interrupt:rescue-pop/ArgumentError"]
#guard predict saved "yes" "method-leave" true =
  ["predicate","rescue","recover ArgumentError","rescue-leave 42","cleanup -","method-leave 42",
   "method-pop","raise Interrupt:method-leave"]
#guard predict saved "yes" "rescue-leave" false =
  ["predicate","rescue","recover ArgumentError","rescue-leave 42","rescue-pop","ensure",
   "cleanup Interrupt:rescue-leave/ArgumentError","ensure-pop","method-pop",
   "raise Interrupt:rescue-leave/ArgumentError"]
#guard predict direct "nil" "gate-2" false =
  ["gate n","cleanup -","method-leave n","return n"]
#guard predict direct "nil" "gate-2" true =
  ["gate n n","gate n","rescue","rescue-miss f","rescue-pop","ensure",
   "cleanup Interrupt:gate","ensure-pop","method-pop","raise Interrupt:gate"]
#guard predict saved "false" "none" false ≠ predict saved "false" "none" true

#print axioms Handlers.protected_pc
#print axioms Handlers.resumed_pc
#print axioms Handlers.outside
#print axioms Handlers.no_reentry
#print axioms Handlers.dispatch_eq
#print axioms Handlers.protect_joined
#print axioms Handlers.body_join
#print axioms Handlers.composed
#print axioms Handlers.binary_sound
#print axioms probe_agreement
end HandlerTests
