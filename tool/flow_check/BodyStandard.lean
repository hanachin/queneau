import BodyProtocols

/-! With just ordinary predicate dispatch, no report about an entry,
    layout, concrete call site, or repetition count is required. The
    production decision implies agreement for every base host, after
    supplying the five specified primitives. -/
namespace Site.Exec.Stack.Standard
open Flow Flow.Machine Predicate

variable {H : Type} {m : Nat} {args : List String} {p : Pool}
  {x y : Body} {plan : Plan} {t : Point}

def only (m : Nat) (args : List String) :=
  (m == 32768 || m == 65536 || m == 4096 && (modes m args).isEmpty) &&
    (!(args.contains "string-conversion") && !(Reads.enabled args || Identity.enabled args)) && (args.filterMap ReturnLaw.parse).isEmpty

private theorem noRule (ok : only m args) (r : Rule) : r.mode ∉ modes m args := by
  simp only [only,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  rcases ok.1.1 with (rfl | rfl) | ⟨_,empty⟩
  · cases r <;> simp [modes,Rule.mode,Offsets.mode,Pieces.mode,OrderTest.mode,Exchange.mode]
    split <;> simp [Globals.Read.mode,Globals.mode] <;> split <;> decide
  · cases r <;> simp [modes,Rule.mode,Offsets.mode,Pieces.mode,OrderTest.mode,Exchange.mode]
    split <;> simp [Globals.Read.mode,Globals.mode] <;> split <;> decide
  · simp [empty]

private theorem noGuard (ok : only m args) {g h : Graph} {k : Nat} :
    ¬Guard.Agrees args p g h k := by
  simp only [only,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at ok
  have no : "string-conversion" ∉ args := by simpa using ok.1.2.1
  rintro ⟨need,proof⟩
  cases need with
  | none => exact no proof.2.1
  | some =>
    rcases proof.2.2.1 with ⟨_,mem,_⟩ | ⟨_,n,v,mem,_⟩
    · exact no mem
    · simp [ok.2] at mem

private def builtin (l : Label) :=
  l.opcode != "send" || [Unary.negate,.nilTest,.eqNil,.neNil,.caseNil].any fun u => decide (l = u.call)

-- Unrelated sends keep the router, lookup and effectful primitive of
-- the original host. Other control-flow operations never route calls.
def install (base : Host H) : Host H := {base with
  vm := fun i => Pred.ordinary (base.vm i)
  router := {base.router with selected := fun p i l => !builtin l && base.router.selected p i l} }

variable {base : Host H} {i : Nat}

private theorem allows {l : Label} (h : builtin l) :
    (install base).router.allow p i l := by simp [install,Router.allow,h]

private theorem allWords (xs : List Unary) (o : Use) :
    (words xs o).all ((install base).router.allow p i) := by
  simp only [words,List.all_append,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro l mem
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp mem
    apply allows
    cases u <;> simp [Unary.code,Unary.binary] at h <;>
      repeat' first | cases h | subst l | rfl
  · intro l mem
    apply allows
    cases o with
    | value => contradiction
    | discard => simp [Use.last] at mem; subst l; rfl
    | test j => simp [Use.last] at mem; subst l; cases j <;> rfl

private theorem prefixAllowed {src : Predicate.Source} (laws : only m args)
    (ok : src.permitted m args p) : src.code.all ((install base).router.allow p i) := by
  cases src with
  | any => rfl
  | literal l v =>
    simp only [Predicate.Source.code,List.all_cons,List.all_nil,Bool.and_true]
    apply allows
    cases l
    simp only [Predicate.Source.permitted,decide_eq_true_eq,loaded] at ok
    split at ok <;> first | contradiction | rfl
  | returned =>
    simp only [only,Bool.and_eq_true,List.isEmpty_iff] at laws
    simp [Predicate.Source.permitted,laws.2] at ok

theorem conditions {a b : Image} {maps : Maps} {initial : Process H}
    (mode : only m args) (linked : LinkedImage m args a b maps) :
    Conditions args a maps (install base) initial := by
  intro _ i _ _ s log _ t mem _
  have valid := (linked.bodies i).permits mem
  obtain ⟨u,v,part⟩ := t
  cases part with
  | same | endPC => exact ⟨trivial,rfl⟩
  | pick | decision | hoist => contradiction
  | terminal e => exact ⟨trivial,allows (l := plain "leave" e) rfl⟩
  | guard => exact False.elim (noGuard mode valid.2)
  | law _ rule _ _ => exact False.elim (noRule mode rule valid.1)
  | identity c _ _ =>
    have auth : c.permitted m args a.pool := valid
    have off : Identity.enabled args = false := by
      simp only [only,Bool.and_eq_true,Bool.not_eq_true'] at mode
      exact (Bool.or_eq_false_iff.mp mode.1.2.2).2
    simp only [only,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at mode
    rcases mode.1.1 with (rfl | rfl) | ⟨rfl,_⟩ <;>
      simp [Identity.Change.permitted,Identity.mode,off] at auth
  | skip c _ _ =>
    have auth : c.permitted m args a.pool := valid
    simp only [only,Bool.and_eq_true,List.isEmpty_iff] at mode
    have off : "string-conversion" ∉ args := by simpa using mode.1.2.1
    simp [Fallthrough.Change.permitted,mode.2,off] at auth
  | read c _ _ _ _ =>
    have auth : c.permitted m args a.pool _ := valid
    have disabled : Reads.enabled args = false := by
      simp only [only,Bool.and_eq_true,Bool.not_eq_true'] at mode
      exact (Bool.or_eq_false_iff.mp mode.1.2.2).1
    simp only [only,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at mode
    rcases mode.1.1 with (rfl | rfl) | ⟨rfl,_⟩ <;>
      simp [Reads.Change.permitted,Reads.mode,disabled] at auth
  | observed c _ _ =>
    have auth : c.permitted m args a.pool := valid
    have noReturns : args.filterMap ReturnLaw.parse = [] := by
      simp only [only,Bool.and_eq_true,List.isEmpty_iff] at mode
      exact mode.2
    refine ⟨Pred.required auth (fun u _ => Pred.standard _ _ u) ?_,?_⟩
    · intro _ _ given
      simp [noReturns] at given
    · simp only [localOnly,Pred.permits,Pred.localOps,Bool.and_eq_true]
      exact ⟨prefixAllowed mode (Bool.and_eq_true_iff.mp auth).1,allWords _ _,allWords _ _⟩

theorem binary {left right : IBF.Input} {count : Nat} (mode : only m args)
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readPair args left right = .ok (some (a,b)) ∧
      ∀ {H : Type} (base : Host H) (i pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b (install base) (start i pc s) (start i pc' s) := by
  obtain ⟨a,b,l,linked,result⟩ := Stack.binary ok
  exact ⟨a,b,l,fun base i pc pc' s entry =>
    result (install base) i pc pc' s entry (conditions mode linked)⟩

end Site.Exec.Stack.Standard
