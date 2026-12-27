import BodyAssignments

/-! Infer truthiness from all incoming paths. Both forms of Ruby's
    conditional assignment are supported: reload, or duplicate and
    store. A branch checking another slot or a later write cannot be
    used as a witness. -/
namespace Site.Exec.Stack.Local
open Flow Flow.Machine Origin Source

-- Which slot did the condition test? A valid program counter and the
-- same slot are required on every path to the branch.
def tested (n : Nat) : List Label → Bool
  | [⟨"getlocal_WC_0",_,[.word idx]⟩]
  | [⟨"setlocal_WC_0",_,[.word idx]⟩,⟨"dup",_,[]⟩] => idx == n+3
  | _ => false

def traceTest (b : Body) (x : Nat) : List Label :=
  match before b x with
  | none => []
  | some op =>
    if op.label.opcode == "setlocal_WC_0" then
      match before b op.pc with
      | some prev => [op.label,prev.label]
      | none => []
    else [op.label]

def checkTest (b : Body) (allow : Label → Bool) (n : Nat) (op : Op) :=
  (op.label.opcode == "branchif" || op.label.opcode == "branchunless") &&
    op.label.operands.isEmpty &&
    tested n (traceTest b op.pc) && preceding b allow (traceTest b op.pc) op.pc

def falsePC (op : Op) :=
  if op.label.opcode == "branchif" then nextPC op else op.dest.getD (nextPC op)

def guarded (a : Image) (i n pc : Nat) (allow : Label → Bool) :=
  let b := atIndex a i
  let cut := checkTest b allow n
  let marks := region b cut pc
  sealedAt b allow pc marks cut && directOnly a i && interior b marks &&
    b.code.toList.all fun op => !incoming marks op ||
      (if cut op then !marks.contains (falsePC op) else unwritten n op.label)

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i n pc : Nat} {s t : State H} {op : Op} {marks : Region}

private theorem same_slot {ls : List Label} (h : Past a host initial i ls pc s)
    (ok : tested n ls) : ∃ v xs, s.stack = v :: xs ∧ s.locals[n]? = some v := by
  unfold tested at ok
  split at ok
  · simp at ok
    subst_vars
    cases h with
    | step _ _ got _ =>
      simp [step,Flow.Machine.advance,localSlot] at got
      split at got
      · contradiction
      split at got
      · contradiction
      rename_i old found
      obtain ⟨rfl,rfl⟩ := got
      exact ⟨old,_,rfl,found⟩
  · simp at ok
    subst_vars
    cases h with
    | step _ _ write prev =>
      cases prev with
      | step _ _ dup _ =>
        simp [step,Flow.Machine.advance] at dup
        split at dup
        · rename_i v xs stack
          simp [stack] at dup
          obtain ⟨rfl,rfl⟩ := dup
          exact ⟨v,xs,stored rfl write⟩
        · contradiction
  · contradiction

private theorem true_value {v : Value} {xs : List Value} {p : Pool} {rt : Runtime H} {k : Nat}
    (kind : op.label.opcode = "branchif" ∨ op.label.opcode = "branchunless")
    (plain : op.label.operands = []) (excluded : ¬marks.contains (falsePC op))
    (stack : s.stack = v :: xs) (go : (step p rt op.label s).2 = .take k t)
    (hit : marks.contains (if k == 0 then op.dest.getD (nextPC op) else nextPC op)) :
    v.truth := by
  by_cases no : v.truth
  · exact no
  simp at no
  rcases kind with eq | eq
  · simp [step,Flow.Machine.advance,eq,plain,stack,branch,no] at go
    simp [falsePC,eq] at excluded
    simp [← go.1,excluded] at hit
  · simp [step,Flow.Machine.advance,eq,plain,stack,branch,no,applyEffect] at go
    split at go
    · simp only [Action.take.injEq] at go
      simp [falsePC,eq] at excluded
      simp [← go.1,excluded] at hit
    · contradiction

def TrueValue (v : Value) : Prop := v.truth

private theorem at_test (init : Started a initial) (privacy : Private a host i n)
    (cut : checkTest (atIndex a i) (host.router.allow a.pool i) n op)
    (excluded : ¬marks.contains (falsePC op)) :
    Boundary a host initial i n TrueValue marks op := by
  intro s seen k t go hit
  simp only [checkTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff] at cut
  obtain ⟨v,xs,stack,read⟩ := same_slot (past init seen cut.2) cut.1.2
  have safe : unwritten n op.label := by
    rcases cut.1.1.1 with eq | eq <;> simp [unwritten,eq]
  have keep := step_keeps privacy op.label s safe
  rw [go] at keep
  exact ⟨v,Eq.trans keep read,true_value cut.1.1.1 cut.1.1.2 excluded stack go hit⟩

theorem true_slot (init : Started a initial) (seen : At a host initial i pc s)
    (cert : guarded a i n pc (host.router.allow a.pool i)) (privacy : Private a host i n) :
    Has TrueValue s n := by
  simp only [guarded,Bool.and_eq_true,List.all_eq_true] at cert
  apply through init seen cert.1.1.1 cert.1.1.2 privacy (no_entry cert.1.2)
  intro op mem flow
  have ok := cert.2 op mem
  simp only [flow,Bool.not_true,Bool.false_or] at ok
  split
  · rename_i yes
    exact at_test init privacy yes (by intro bad; simp [yes,bad] at ok)
  · rename_i no
    simpa [no] using ok

-- Exclude nil and false *only* on a path with a verified truth guard.
def Contract (domain : Nat → Prop) (filtered : Bool) (v : Value) :=
  if filtered then TrueValue v → IsNumber domain v else IsNumber domain v

theorem from_assignment {domain : Nat → Prop} {exits : Op → Bool}
    (init : Started a initial) (seen : At a host initial i pc s)
    (cert : strategy a i n pc (host.router.allow a.pool i) = some exits)
    (privacy : Private a host i n)
    (known : Stores a host initial i n pc exits
      (Contract domain (guarded a i n pc (host.router.allow a.pool i)))) :
    Slot domain s n := by
  obtain ⟨v,read,fact⟩ := assigned_slot init seen (strategy_ok cert) privacy known
  refine ⟨v,read,?_⟩
  unfold Contract at fact
  split at fact
  · obtain ⟨w,got,yes⟩ := true_slot init seen (by assumption) privacy
    rw [read] at got
    exact fact ((Option.some.inj got).symm ▸ yes)
  · exact fact

end Site.Exec.Stack.Local
