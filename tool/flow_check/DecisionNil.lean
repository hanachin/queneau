import BodyAnswers

/-! A value already present before optional dispatch. Either the VM
    loaded a local, or it assigned a duplicate while keeping the
    original. This proves that a successful producer leaves an operand
    even for a malformed initial VM stack or an out-of-bounds slot. -/
namespace Site.Exec.Decision
open Flow Flow.Machine

inductive Load where
  | localSlot (n event : Nat)
  | save (n event : Nat)
  deriving DecidableEq

def Load.code : Load → List Label
  | .localSlot n e => [word "getlocal_WC_0" n e]
  | .save n e => [plain "dup",word "setlocal_WC_0" n e]

variable {H : Type} {p : Pool} {vm : Runtime H} {s t : State H} {log hist : History}

theorem Load.operand {q : Load} (exec : along p vm q.code (.live s log) = .live t hist) :
    ∃ v tail, t.stack = v :: tail := by
  cases q with
  | localSlot n e =>
    have eq : step p vm (word "getlocal_WC_0" n e) s =
        (⟨word "getlocal_WC_0" n e,s.stack,false⟩,Machine.localSlot true n s) := by rfl
    simp only [code,along,List.foldl_cons,List.foldl_nil,scalar,eq,record,Bool.false_eq_true,if_false] at exec
    by_cases low : n < 3
    · simp [Machine.localSlot,low] at exec
    cases h : s.locals[n-3]? <;> simp [Machine.localSlot,low,h] at exec
    obtain ⟨rfl,rfl⟩ := exec
    exact ⟨_,_,rfl⟩
  | save n e =>
    obtain ⟨stack,locals,receiver,world⟩ := s
    cases stack with
    | nil =>
      change Batch.stop (.invalid : Result H) log = _ at exec
      contradiction
    | cons v tail =>
      let copied : State H := ⟨v::v::tail,locals,receiver,world⟩
      have eq : step p vm (word "setlocal_WC_0" n e) copied =
          (⟨word "setlocal_WC_0" n e,copied.stack,false⟩,Machine.localSlot false n copied) := by rfl
      change scalar p vm (word "setlocal_WC_0" n e) (.live copied log) = _ at exec
      simp only [scalar,eq,record,Bool.false_eq_true,if_false] at exec
      by_cases low : n < 3
      · simp [Machine.localSlot,low] at exec
      cases hit : locals[n-3]? <;> simp [Machine.localSlot,low,hit,copied] at exec
      obtain ⟨rfl,rfl⟩ := exec
      exact ⟨_,_,rfl⟩

/-! One exact explicit send on nil, with no arguments or one literal
    Symbol. The instruction and symbol operands still use the shared
    pool. The promise says nothing about other receivers. -/
structure NilCall where
  mid : Nat
  method : String
  arg : Option (Nat × String)
  result : Option Bool
  deriving DecidableEq

def NilCall.label (q : NilCall) : Label :=
  ⟨"send",0,[.call (q.mid+1) 16 (if q.arg.isSome then 1 else 0) [], .word 0]⟩

def NilCall.rule (q : NilCall) :=
  let sym := (q.arg.map fun x => "/sym/" ++ x.2).getD ""
  let out := (q.result.map toString).getD "nil"
  "nil-result:" ++ q.method ++ sym ++ ":" ++ out

def NilCall.legal (args : List String) (p : Pool) (q : NilCall) :=
  args.contains q.rule && ReturnLaw.method p q.mid == some q.method &&
    q.arg.all fun (id,key) => ReturnLaw.method p id == some key

def NilCall.before (q : NilCall) (s : State H) : State H :=
  match q.arg with
  | none => {s with stack := .nil::s.stack}
  | some (id,_) => {s with stack := .ref id::.nil::s.stack}

def NilCall.after (q : NilCall) (s : State H) :=
  {s with stack := ((q.result.map Value.bool).getD .nil)::s.stack}

def NilCall.promise (p : Pool) (vm : Runtime H) (q : NilCall) :=
  ∀ state, vm.primitive p q.label (q.before state) = .ok (q.after state)

theorem NilCall.action {q : NilCall} (h : q.promise p vm) (s : State H) (log : History) :
    scalar p vm q.label (.live (q.before s) log) = .live (q.after s) log := by
  have ok := h s
  unfold label at ok ⊢
  simp [scalar,step,Machine.advance,ok,applyEffect,record]

theorem NilCall.identified {q : NilCall} {args : List String} (ok : q.legal args p) :
    q.rule ∈ args ∧ ReturnLaw.method p q.mid = some q.method ∧
      ∀ id key, q.arg = some (id,key) → ReturnLaw.method p id = some key := by
  simp only [legal,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,Option.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,fun id key h => ok.2 (id,key) h⟩

end Site.Exec.Decision
