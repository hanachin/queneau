import experiments.NestedCheck

namespace NestedTests
open Nested NestedProbe Flow.Machine Contexts

def inner (a : Action) : Layer := ⟨⟨4,.named "ArgumentError",33⟩,a,⟨5,26⟩,.value⟩
def outer : Layer := ⟨⟨6,.named "Exception",37⟩,.value,⟨7,27⟩,.value⟩

def ticket (a : Action) : Ticket :=
  ⟨2,⟨⟨5,25,some 3⟩,⟨0,0,24,4⟩,none⟩,⟨[inner a,outer],"visit",22⟩,36,33⟩

-- Proof for the test world, independently of the particular placement
-- of interrupt injection and the depth and actions in the decoded pair.
theorem probe_agreement (t : Ticket) (test inject : String)
    (nf : HandlerProbe.input test ≠ .bool false)
    (ok : t.plan.gate.saved ≠ none ∨ HandlerProbe.input test ≠ .nil)
    (l : 0 < t.left) (r : 0 < t.right) :
    predict t test inject false = predict t test inject true := by
  have ready := HandlerProbe.ready t.plan test inject nf ok
  obtain ⟨out,a,b⟩ := composed (runtime t.shape.layers test inject) _ t.plan t.shape {}
    ready l (Nat.le_refl _) r (Nat.le_refl _)
  change run _ _ (t.program false) (t.program false).stop _ = _ at a
  change run _ _ (t.program true) (t.program true).stop _ = _ at b
  unfold predict
  dsimp only
  rw [a,b]

def ls := [inner .ret,outer]
#guard lookup ls 36 36 true = some ⟨.recover (inner .ret).handler,0,36,37,0⟩
#guard lookup ls 36 36 false = some ⟨.cleanup (inner .ret).cleanup,0,37,42,1⟩
#guard lookup ls 36 37 true = lookup ls 36 37 false
#guard lookup ls 36 41 true = some ⟨.recover outer.handler,0,42,43,0⟩
#guard lookup ls 36 42 true = lookup ls 36 41 true
#guard lookup ls 36 42 false = some ⟨.cleanup outer.cleanup,0,43,48,1⟩
#guard lookup ls 36 43 true = lookup ls 36 42 false
#guard lookup ls 36 48 true = none

def transfer := ["predicate","rescue@0","recover ArgumentError","rescue-pop","ensure@0",
                 "cleanup -","ensure-pop","ensure@1","finalize -","ensure-pop"]

#guard predict (ticket .ret) "yes" "none" false =
  transfer ++ ["block-pop","method-pop","return 42"]
#guard predict (ticket .brk) "yes" "none" true =
  transfer ++ ["block-pop","finish 42","method-leave 70","return 70"]
#guard predict (ticket .nxt) "yes" "none" false =
  transfer ++ ["block-leave 42","visit 42","finish 60","method-leave 70","return 70"]
#guard predict (ticket .value) "yes" "none" true =
  ["predicate","rescue@0","recover ArgumentError","rescue-leave 42","cleanup -","finalize -",
   "block-leave 42","visit 42","finish 60","method-leave 70","return 70"]

-- An interrupt before the first pop completes can enter the outer
-- rescue. At the second pop its range has already ended.
#guard predict (ticket .ret) "yes" "ensure-pop" true =
  ["predicate","rescue@0","recover ArgumentError","rescue-pop","ensure@0","cleanup -",
   "ensure-pop","ensure-pop","rescue@1","fallback Interrupt:ensure-pop","rescue-leave 37",
   "finalize -","block-leave 37","visit 37","finish 60","method-leave 70","return 70"]
#guard predict (ticket .ret) "yes" "ensure-pop-2" false =
  transfer ++ ["ensure-pop","block-pop","method-pop","raise Interrupt:ensure-pop"]
#guard (predict (ticket .brk) "cleanup" "ensure-pop" false).contains
  "fallback Interrupt:ensure-pop/RuntimeError:cleanup"
#guard (predict (ticket .nxt) "cascade" "none" true).getLast? =
  some "raise RuntimeError:finalize/RuntimeError:fallback/RuntimeError:cleanup/RuntimeError:recover/ArgumentError"

def withCleanup (a b : Action) : Ticket :=
  let t := ticket a
  {t with shape := {t.shape with layers := [{inner a with onCleanup := b},outer]}}

-- Inline and child copies both override the previous result. If the
-- inline send fails, its throw must not run.
#guard predict (withCleanup .ret .brk) "yes" "none" true =
  transfer ++ ["block-pop","finish 91","method-leave 70","return 70"]
#guard predict (withCleanup .brk .ret) "yes" "none" false =
  transfer ++ ["block-pop","method-pop","return 91"]
#guard predict (withCleanup .ret .nxt) "yes" "none" false =
  transfer ++ ["block-leave 91","visit 91","finish 60","method-leave 70","return 70"]
#guard predict (withCleanup .value .ret) "no" "none" true =
  ["predicate","gate f","cleanup -","ensure@1","finalize -","ensure-pop","block-pop",
   "method-pop","return 91"]
#guard predict (withCleanup .ret .ret) "recover" "none" false =
  ["predicate","rescue@0","recover ArgumentError","rescue-pop","ensure@0",
   "cleanup RuntimeError:recover/ArgumentError","ensure-pop","ensure@1","finalize -","ensure-pop",
   "block-pop","method-pop","return 91"]
#guard (predict (withCleanup .ret .ret) "cleanup" "none" false).contains "fallback RuntimeError:cleanup"

#print axioms lookup_relocated
#print axioms overrides_transfer
#print axioms overrides_value
#print axioms first_raise
#print axioms first_control
#print axioms from_rescue
#print axioms past_cleanup
#print axioms preserves_transfer
#print axioms replaces_transfer
#print axioms interrupted_transfer
#print axioms atPC_eq
#print axioms unwind_eq
#print axioms return_target
#print axioms break_target
#print axioms next_target
#print axioms protect_joined
#print axioms composed
#print axioms named_call
#print axioms binary_sound
#print axioms probe_agreement
end NestedTests
