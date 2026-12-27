import experiments.RepeatCheck

namespace RepeatTests
open Repeat RepeatProbe Flow.Machine Contexts
open HandlerProbe (World Errors)

def inner : Nested.Layer := ⟨⟨4,.named "ArgumentError",33⟩,.value,⟨5,26⟩,.value⟩
def outer : Nested.Layer := ⟨⟨6,.named "Exception",37⟩,.value,⟨7,27⟩,.value⟩

def ticket (jump : Restart) (form : Form := .guarded) : Ticket :=
  ⟨2,⟨⟨5,25,some 3⟩,⟨0,0,24,4⟩,none⟩,⟨[⟨inner,some ⟨jump,form⟩⟩,⟨outer,none⟩],"visit",22⟩,36,33⟩

theorem prepared (g : Branches.Gate) (test : String) (p : Composition.Plan) (w : World) :
    Composition.ReadyAt (ops g test) p w := by
  apply Composition.ready_of_string
  intro cls u _
  refine ⟨[],[],rfl,rfl,rfl,rfl,rfl,?_⟩
  intro msg t _
  exact ⟨rfl,fun _ _ _ => rfl⟩

-- For these test inputs the premises hold at every entry, even after
-- an interrupt changes the route through the outer handlers.
theorem ready (p : Branches.Plan) (test inject : String)
    (nf : HandlerProbe.input test ≠ .bool false)
    (ok : p.gate.saved ≠ none ∨ HandlerProbe.input test ≠ .nil) (w : World) :
    Branches.Requires (env p.gate test inject) p w := by
  let e := env p.gate test inject
  have read : e.runtime.read p.gate.slot w = input test w := by
    simp [e,env,HandlerProbe.env,Branches.Env.runtime,ops]
  refine ⟨?_,?_,fun _ u _ q _ => prepared p.gate test q u⟩
  · rw [read]
    unfold input
    split <;> simp [nf]
  · intro direct nil
    rw [read] at nil
    unfold input at nil
    split at nil
    · exact False.elim (ok.elim (· direct) (· nil))
    · contradiction

theorem probe_agreement (t : Ticket) (test inject : String)
    (nf : HandlerProbe.input test ≠ .bool false)
    (ok : t.plan.gate.saved ≠ none ∨ HandlerProbe.input test ≠ .nil)
    (l : 0 < t.left) (r : 0 < t.right) :
    predict t test inject false = predict t test inject true := by
  have h : Agreement (runtime t test inject) (env t.plan.gate test inject)
      (t.program false) (t.program true) {} :=
    all_rounds _ _ t.plan t.shape {} l r (fun _ _ _ _ => ready _ test inject nf ok _)
  obtain ⟨st,a,b⟩ := h 24
  unfold predict
  rw [a,b]

-- A predicate that always succeeds and an unconditional retry. No
-- timeout or bound is used, and the caller will never receive a value.
def looping := ticket .retry .bare
def stuck : Runtime World Errors :=
  let rt := runtime looping "once" "none"
  {rt with
    visit := fun _ _ w => .yieldTo w
    enter := fun _ w => w
    vm := {rt.vm with enter := fun _ w => w}
    popJump := fun _ _ w => .ok w}
def always : Branches.Env World Errors :=
  {env looping.plan.gate "once" "none" with call := fun _ _ w => .ok (.bool true) w}
def live : World := {saved := .bool true}

theorem retries_forever : Forever stuck always (looping.program false) live := by
  apply keeps_repeating _ _ (fun _ w => w = live)
  · exact ⟨live,rfl,rfl⟩
  · rintro k _ rfl
    exact ⟨some .retry,live,rfl,rfl⟩

theorem still_retries : Forever stuck always (looping.program true) live := by
  have h : Agreement stuck always (looping.program false) (looping.program true) live := by
    apply all_rounds _ _ looping.plan looping.shape _ (by decide) (by decide)
    intro _ k u _
    refine ⟨?_,?_,fun _ w _ q _ => prepared _ _ q w⟩
    · simp [always,Branches.Env.runtime,env,ops,input,HandlerProbe.input]
    · intro direct
      contradiction
  exact (same_infinite _ _ h).mp retries_forever

def first := ["yield 1","entry 0 object n","predicate 1","rescue@0",
              "recover ArgumentError","rescue-pop"]
def again := ["entry 0 object t","predicate 2","rescue@0","recover ArgumentError",
              "rescue-skip f","rescue-leave n","cleanup -","finalize -","block-leave n",
              "received n","finish 60","method-leave 70","return 70"]
def ensures := ["ensure@0","cleanup -","ensure-pop","ensure@1","finalize -","ensure-pop"]

#guard predict (ticket .retry) "once" "none" false = first ++ again
#guard predict (ticket .redo) "once" "none" true = first ++ ensures ++ again
#guard predict (ticket .redo) "once" "ensure-pop-2" false =
  first ++ ensures ++ ["ensure-pop","block-pop","method-pop","raise Interrupt:ensure-pop"]
#guard (predict (ticket .retry .bare) "once" "rescue-pop-2" true).contains
  "fallback Interrupt:rescue-pop/ArgumentError"
#guard (predict (ticket .redo) "three" "none" true).count "entry 0 object n" = 3
#guard (predict (ticket .retry) "repeat" "none" false).contains "fallback RuntimeError:predicate"
#guard (predict (ticket .redo) "between" "none" true).getLast? = some "raise RuntimeError:between"
#guard predict (ticket .retry) "zero" "none" true = ["finish 60","method-leave 70","return 70"]

-- First yield agrees. Only the second yield supplies false, causing
-- the rewritten call to raise and exposing another interrupt point.
def bad := predict (ticket .retry .bare) "false" "rescue-leave"
#guard (bad false).takeWhile (· != "yield 2") = (bad true).takeWhile (· != "yield 2")
#guard (bad false).getLast? = some "return 70"
#guard (bad true).getLast? = some "raise Interrupt:rescue-leave/NoMethodError"

#print axioms retry_target
#print axioms redo_cleanup
#print axioms redo_target
#print axioms checked_redo
#print axioms retry_skips
#print axioms retry_bypasses_outer
#print axioms redo_interrupted
#print axioms atPC_eq
#print axioms unwind_eq
#print axioms restart_keeps_frame
#print axioms next_yields
#print axioms protect_joined
#print axioms all_rounds
#print axioms keeps_repeating
#print axioms same_termination
#print axioms same_infinite
#print axioms infinite_not_done
#print axioms named_call
#print axioms binary_sound
#print axioms probe_agreement
#print axioms retries_forever
#print axioms still_retries
end RepeatTests
