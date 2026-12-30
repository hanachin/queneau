import SiteDetails

/-! Recheck the scope of a named number at the public binary entry point.
    These theorems concern the plan behind a successful check. They
    neither assume the report is a proof nor use it to authorize edits. -/
namespace Site.FileNumber
open Flow

def previous (rule : Rule) (name : String) : List String :=
  match rule with
  | .orderTest .. => ["number:" ++ name,"numeric-predicates","integer-order:" ++ name]
  | _ => ["number:" ++ name,"numeric-predicates"]

variable {args : List String} {p : Pool} {a b : Body} {r : Rule}
  {l : Label} {file name : String}

-- A path grant identifies the same operand on both sides. When the
-- compiler also reverses the order of a call, changing the scope of
-- the numeric premise cannot create the required order permission.
private theorem exchange {q : OrderTest}
    (w : Witness args p a b (.orderTest q) l file name) :
    "integer-order:" ++ name ∈ args ∧
      ∀ keep : List String, "integer-order:" ++ name ∈ keep →
        q.exchange.valid keep p (producer p a) := by
  have source := w.source
  simp only [operand,Option.some.injEq] at source
  have required : q.exchange.declaration (producer p a) = some ("integer-order:" ++ name) := by
    simp [Exchange.Change.declaration,OrderTest.exchange,OrderTest.expression,source,w.old]
  have ok := (OrderTest.permissions w.permission).2.2.1
  simp only [Exchange.Change.valid,required,Option.any_some,List.contains_iff_mem,Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1.1.2,fun _ order => ⟨⟨⟨ok.1.1.1,order⟩,ok.1.2⟩,ok.2⟩⟩

private theorem again (w : Witness args p a b r l file name)
    {keep : List String}
    (active : numericEnabled keep) (allowed : numeric keep p a l)
    (order : ∀ q, r = .orderTest q → "integer-order:" ++ name ∈ keep) :
    authorized keep p a r := by
  have old := w.source
  have ok := w.permission
  cases r <;> try contradiction
  case number load t =>
    simp only [operand] at old
    cases given : numeric args p a l
    · simp [authorized,old,given] at ok
    · simpa [authorized,old,given,allowed] using ok
  case reversed q event t =>
    simp only [operand,Option.some.injEq] at old
    subst q
    have read : l.opcode = "getlocal_WC_0" ∧ l.event = 0 := by
      simp only [authorized,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      rcases ok with ⟨direct,_⟩ | ordered
      · exact direct
      obtain ⟨_,⟨_,_,rfl,_⟩,_⟩ := OrderedRead.components ordered
      exact ⟨rfl,rfl⟩
    simp [authorized,read,allowed]
  case orderTest q =>
    simp only [operand,Option.some.injEq] at old
    simp only [authorized,OrderTest.valid,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨⟨⟨active,ok.1.1.1.2⟩,(exchange w).2 keep (order q rfl)⟩,old.symm ▸ allowed⟩,ok.2⟩

-- Replay just this rule using the two older global declarations. Any
-- additional order permission comes from the original caller.
theorem Witness.replay (w : Witness args p a b r l file name) :
    (∀ k ∈ previous r name, k = "number:" ++ name ∨ k = "numeric-predicates" ∨ k ∈ args) ∧
      authorized (previous r name) p a r ∧ independent (previous r name) p a r := by
  have order : ∀ q, r = .orderTest q → "integer-order:" ++ name ∈ args := by
    rintro q rfl
    exact (exchange w).1
  have before : ordinaryNumber (previous r name) p a l := by
    unfold previous
    split <;> exact (w.wider _).1
  refine ⟨?_,again w ?_ (by simp [numeric,before]) ?_,?_⟩
  · unfold previous
    split
    · rename_i q
      simp [order q rfl]
    · simp
  · unfold previous
    split <;> rfl
  · rintro q rfl
    simp [previous]
  · have old := w.source
    cases r <;> simp [operand] at old
    case number => simp [independent,old,before]
    case reversed => subst l; exact Bool.or_eq_true_iff.mpr (.inl before)
    case orderTest => simp [independent,old,before]

-- The report for a standalone use names just the file grant and, for
-- a swap followed by a predicate, the separate integer-order contract.
theorem Witness.standalone (w : Witness args p a b r l file name)
    (only : independent args p a r = false) :
    let keep := terms r file name
    declared args p a r = some keep ∧ required p b r = some keep ∧
      keep ⊆ args ∧ "numeric-predicates" ∉ keep ∧
      permit keep p a l = some (term file name) ∧ permit keep p b l = some (term file name) ∧
      aligned keep p a b r ∧ authorized keep p a r := by
  let keep := terms r file name
  have haveKey : term file name ∈ keep := by unfold keep terms; split <;> simp
  have on : enabled keep = true := by
    apply List.any_eq_true.mpr
    exact ⟨_,haveKey,by simp [term]⟩
  have receipt : ∀ z, path p z = some file → producer p z l = some name →
      permit keep p z l = some (term file name) := by
    intro z atPath got
    simp [permit,guard,on,atPath,got,haveKey,w.spelling]
  have first := receipt a w.before w.old
  refine ⟨by simp [declared,guard,only,w.receipt,required,w.source,w.before,w.old],
    by simp [required,w.source,w.after,w.new],?_,?_,first,receipt b w.after w.new,
    by simp [aligned,w.source,w.before,w.after,w.old,w.new],
    again w (keep := keep) (by simp [numericEnabled,on]) (by simp [numeric,first]) ?_⟩
  · unfold terms
    split
    · simp [List.cons_subset,w.granted,(exchange w).1]
    · simp [List.cons_subset,w.granted]
  · have different : "numeric-predicates" ≠ term file name := by
      intro eq
      have tagged : "file-number:".toList.isPrefixOf (term file name).toList := by simp [term]
      rw [← eq] at tagged
      contradiction
    unfold terms
    split
    · have distinct : "numeric-predicates" ≠ "integer-order:" ++ name := by
        intro eq
        have tagged : "integer-order:".toList.isPrefixOf ("integer-order:" ++ name).toList := by simp
        rw [← eq] at tagged
        contradiction
      simp [different,distinct]
    · simp [different]
  · rintro q rfl
    simp [keep,terms]

-- For a fixed comparison and its actual producer, a file grant is
-- necessary as well as sufficient when no global numeric law is available.
-- This says nothing about a different point map or a different rule.
theorem Witness.exact_without_global (w : Witness args p a b r l file name)
    {other : List String} (absent : "numeric-predicates" ∉ other) :
    authorized other p a r ↔ terms r file name ⊆ other := by
  constructor
  · intro allowed
    have target : comparison r := by
      have old := w.source
      cases r <;> first | rfl | contradiction
    have same : aligned other p a b r := by
      simp [aligned,w.source,w.before,w.after,w.old,w.new]
    have only := needs_file (p := p) (a := a) absent target
    obtain ⟨k,f,n,actual⟩ := checked allowed same only
    have heq : k = l := Option.some.inj (actual.source.symm.trans w.source)
    subst k
    have hfile : f = file := Option.some.inj (actual.before.symm.trans w.before)
    have hname : n = name := Option.some.inj (actual.old.symm.trans w.old)
    subst f
    subst n
    exact (actual.standalone only).2.2.1
  · intro sub
    have key : term file name ∈ other := sub (by unfold terms; split <;> simp)
    have on : enabled other = true := by
      apply List.any_eq_true.mpr
      exact ⟨_,key,by simp [term]⟩
    have grant : permit other p a l = some (term file name) := by
      simp [permit,guard,on,w.before,w.old,key,w.spelling]
    refine again w (by simp [numericEnabled,on]) (by simp [numeric,grant]) ?_
    rintro q rfl
    apply sub
    simp [terms]

end Site.FileNumber

namespace Site.Exec.Stack.Composed
open Flow Flow.Machine
variable {args : List String} {a b : Image} {i first u v : Nat} {t : Point} {rule : Rule}

theorem file_number (ok : accept args a b)
    (mem : t ∈ maps args a b i) (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    FileOrEvidence args a b i t rule := by
  have ev := checked ok
  cases permission : NumberAdmission.ordinary args a i t with
  | false => exact .inr ⟨permission,receipt ev mem permission⟩
  | true =>
    obtain ⟨r,point⟩ := (ev.linked.bodies i).point mem
    simp only [NumberAdmission.ordinary,part] at permission
    exact .inl (file_number_with_hints (NumberAdmission.search_subset args a b) point part permission only)

end Site.Exec.Stack.Composed

namespace Site.Details

open Flow Flow.Machine Exec Exec.Stack

-- A certificate applies to the plan selected for the pair, not to any
-- proposed match at another location or to an arbitrary line of JSON.
def ScopedPlan (args : List String) (a b : Image) (f : Maps) : Prop :=
  a.pool = b.pool ∧ ∀ ⦃i t first rule u v⦄, t ∈ f i → t.part = .law first rule u v →
    FileNumber.independent args a.pool (atIndex a i) rule = false →
    FileOrEvidence args a b i t rule

variable {m : Nat} {args : List String} {a b : Image} {c : Selection}

private theorem scoped_basic (ok : Exec.check m args a b) :
    ScopedPlan args a b (plans m args a b) := by
  obtain ⟨h,rows⟩ := Exec.checked ok
  have ev := linked_certificates (evidence h) rows
  refine ⟨ev.pool,?_⟩
  intro i t first rule u v mem part only
  obtain ⟨r,point⟩ := (ev.bodies i).point mem
  exact .inl (file_number_at point part only)

private theorem scoped_direct (ok : Jumps.accept m args a b) :
    ScopedPlan args a b (Jumps.maps m args a b) := by
  refine ⟨(Jumps.accepted ok).2.1.pool,?_⟩
  intro i t first rule u v mem part only
  exact .inl (file_number_direct (.inl ⟨ok,mem⟩) part only).2

private theorem scoped_branch (ok : Elision.accept m args a b) :
    ScopedPlan args a b (Elision.maps m args a b) := by
  refine ⟨(Elision.accepted ok).2.1.pool,?_⟩
  intro i t first rule u v mem part only
  exact .inl (file_number_direct (.inr (.inl ⟨ok,mem⟩)) part only).2

private theorem scoped_moves (ok : Frames.Mixed.accept args a b) :
    ScopedPlan args a b (Frames.Mixed.maps args a b) := by
  refine ⟨(Frames.Mixed.checked ok).linked.pool,?_⟩
  intro i t first rule u v mem part only
  exact .inl (file_number_direct (m:=4096) (.inr (.inr ⟨rfl,ok,mem⟩)) part only).2

theorem scoped_selection (ok : selection m args a b = some c) : ScopedPlan args a b c.maps := by
  unfold selection at ok
  dsimp only at ok
  split at ok
  · split at ok
    · rename_i valid
      cases ok
      exact ⟨(Composed.checked valid).linked.pool,fun ⦃_ _ _ _ _ _⦄ mem => Composed.file_number valid mem⟩
    · cases valid : Frames.Mixed.accept args a b with
      | true =>
        simp [valid,guard] at ok
        subst c
        exact scoped_moves valid
      | false =>
        simp [valid,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨grant,rfl⟩ := ok
        exact ⟨(Frames.Mixed.Numbers.checked grant).frame.linked.pool,
          fun ⦃_ _ _ _ _ _⦄ mem => Frames.Mixed.Numbers.file_number grant mem⟩
  · split at ok
    · rename_i accepted
      simp only [pure,bind,Option.bind,Option.some.injEq] at ok
      subst c
      dsimp only
      split
      · rename_i branch
        exact scoped_branch (Bool.and_eq_true_iff.mp branch).2
      · rename_i noBranch
        have prev := (Bool.or_eq_true_iff.mp accepted).resolve_right noBranch
        split
        · rename_i forward
          exact scoped_direct (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp forward).1).2
        · rename_i noJump
          have plain := (Bool.or_eq_true_iff.mp prev).resolve_right noJump
          exact scoped_basic (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp plain).1).2
    · simp only [pure,bind,Option.bind] at ok
      split at ok
      · rename_i valid
        cases ok
        refine ⟨(NumberAdmission.linked valid).pool,?_⟩
        intro i t first rule u v mem
        exact NumberAdmission.file_number valid mem
      · simp only [guard] at ok
        split at ok <;> try contradiction
        rename_i allowed
        split at allowed <;> try contradiction
        rename_i active
        have valid := (Bool.and_eq_true_iff.mp active).2
        cases ok
        refine ⟨(Elision.accepted (ScopedPolls.checked valid).linked).2.1.pool,?_⟩
        intro i t first rule u v mem
        exact ScopedPolls.file_number valid mem

variable {n : Nat} {prior : Option Batch.Saved} {left right : IBF.Input}

-- Recover which of the two unprojected plans was checked. The jump
-- plan is only available in its own mode or on a direct miss.
private theorem jump_kind (read : readPair args left right = .ok (some (a,b)))
    (ok : (Jumps.dispatch m args prior left right).1 = .ok (some n)) :
    (Jumps.dispatch m args prior left right).2.2 = !(m != Jumps.mode && Exec.check m args a b) := by
  unfold Jumps.dispatch at ok ⊢
  split at ok
  · rename_i isJump
    simp [isJump,bne,Jumps.tagged]
  rename_i plain
  rw [if_neg plain]
  generalize job : Batch.dispatch m args prior left right = saved at ok ⊢
  obtain ⟨answer,next⟩ := saved
  have eq := Batch.dispatch_eq m args prior left right
  rw [job] at eq
  have notJump : (m != Jumps.mode) = true := by simp [bne,plain]
  cases answer with
  | error => contradiction
  | ok option =>
    cases valid : Exec.check m args a b <;>
      simp [Exec.verify,read,valid,bind,Except.bind,pure,Except.pure] at eq
    · subst option
      simp only at ok ⊢
      split at ok
      · rename_i allowed
        simp [allowed,Jumps.tagged,notJump]
      · simp at ok
    · subst option
      simp [notJump]

private theorem eligible_first (read : readPair args left right = .ok (some (a,b)))
    (ok : (Compatibility.dispatch m args prior left right).1 = .ok (some n)) :
    let direct := m != Jumps.mode && Exec.check m args a b
    (direct && Compatibility.approved args a (plans m args a b)) ||
      (!direct && Jumps.accept m args a b && Compatibility.approved args a (Jumps.maps m args a b)) := by
  dsimp only
  unfold Compatibility.dispatch at ok
  generalize e : Jumps.dispatch m args prior left right = result at ok
  obtain ⟨answer,next,jump⟩ := result
  cases answer with
  | error => contradiction
  | ok val =>
    cases val with
    | none => simp at ok
    | some count =>
      have got : (Jumps.dispatch m args prior left right).1 = .ok (some count) := by rw [e]
      have kind := jump_kind read got
      have raw := Jumps.dispatch_sound got
      rw [e] at raw kind
      simp only [Batch.inputs_eq] at ok
      simp [Compatibility.filter,read,bind,Except.bind,pure,Except.pure] at ok
      split at ok
      case isFalse => simp at ok
      rename_i auth
      cases jump
      · simp [Compatibility.route] at auth
        simp at kind
        simp [kind,auth]
      · simp [Compatibility.route] at auth
        simp only [if_true] at raw
        obtain ⟨x,y,ident,pass⟩ := Jumps.decoded raw
        rw [read] at ident
        cases ident
        simp [← kind,pass,auth]

-- The dispatch result is sufficient to select a checked plan. It
-- supplies no evidence about a user declaration at runtime.
private def Eligible (m : Nat) (args : List String) (a b : Image) : Prop :=
  if m == Composed.mode then
    Composed.accept args a b ∨ Frames.Mixed.accept args a b ∨ Frames.Mixed.Numbers.accept args a b
  else
    let direct := m != Jumps.mode && Exec.check m args a b
    ((direct && Compatibility.approved args a (plans m args a b)) ||
      (!direct && Jumps.accept m args a b && Compatibility.approved args a (Jumps.maps m args a b))) = true ∨
    Elision.accept m args a b ∨ NumberAdmission.accept m args a b ∨
      (m = 4096 ∧ ScopedPolls.accept args a b)

private theorem eligible (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ Eligible m args a b := by
  unfold dispatch at ok
  unfold Eligible
  split at ok
  · rename_i mode
    simp only [mode,if_true]
    rcases Frames.Mixed.dispatch_checked ok with first|second|third
    · obtain ⟨x,y,read,valid,_⟩ := Composed.decoded first
      exact ⟨x,y,read,.inl valid⟩
    · obtain ⟨x,y,read,valid,_⟩ := Frames.Mixed.decoded (gate:=Frames.Mixed.accept args) second
      exact ⟨x,y,read,.inr (.inl valid)⟩
    · obtain ⟨x,y,read,valid,_⟩ := Frames.Mixed.decoded (gate:=Frames.Mixed.Numbers.accept args) third
      exact ⟨x,y,read,.inr (.inr valid)⟩
  · rename_i mode
    simp only [if_neg mode]
    rcases ScopedPolls.dispatch_sound ok with more|⟨tag,proj⟩
    · rcases NumberAdmission.dispatch_sound more with previous|num
      · rcases Elision.dispatch_sound previous with old|branch
        · obtain ⟨x,y,read,_⟩ := Compatibility.dispatch_sound old
          exact ⟨x,y,read,.inl (eligible_first read old)⟩
        · obtain ⟨x,y,read,valid⟩ := Elision.decoded branch
          exact ⟨x,y,read,.inr (.inl valid)⟩
      · obtain ⟨x,y,read,valid⟩ := NumberAdmission.decoded num
        exact ⟨x,y,read,.inr (.inr (.inl valid))⟩
    · obtain ⟨x,y,read,valid,_⟩ := ScopedPolls.decoded proj
      exact ⟨x,y,read,.inr (.inr (.inr ⟨tag,valid⟩))⟩

private theorem picked (ok : Eligible m args a b) : (selection m args a b).isSome := by
  unfold selection
  unfold Eligible at ok
  dsimp only
  split
  · rename_i mode
    simp only [mode,if_true] at ok
    split
    · rfl
    · rename_i notComposed
      rcases ok.resolve_left notComposed with moves|numbers
      · simp [moves,guard]
      · cases Frames.Mixed.accept args a b <;> simp [numbers,guard]
  · rename_i mode
    simp only [if_neg mode] at ok
    split
    · rfl
    · rename_i none
      have miss := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr none)
      obtain ⟨basic,noBranch⟩ := miss
      have first := Bool.or_eq_false_iff.mp basic
      simp only [first.1,first.2,Bool.not_false,Bool.true_and] at noBranch
      have extra := (ok.resolve_left (by rw [basic]; decide)).resolve_left (by rw [noBranch]; decide)
      rcases extra with numeric|polls
      · simp [numeric]
      · cases NumberAdmission.accept m args a b <;> simp [polls.1,polls.2,guard]

open Lean (Json)

theorem scoped_inspect {rows : Array Json}
    (ok : inspect m args left right = some (n,rows)) :
    ∃ a b c, readPair args left right = .ok (some (a,b)) ∧
      selection m args a b = some c ∧
      ScopedPlan args a b c.maps := by
  unfold inspect at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i good
  have read := congrArg Prod.fst good
  rw [Batch.inputs_eq] at read
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨picked,sel,_⟩ := ok
  exact ⟨_,_,picked,read,sel,scoped_selection sel⟩

-- The cache can contain any previous query. The plan is recomputed
-- from the images of this query even when no explanation is requested.
theorem scoped_dispatch (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    ∃ a b c, readPair args left right = .ok (some (a,b)) ∧
      selection m args a b = some c ∧ ScopedPlan args a b c.maps := by
  obtain ⟨a,b,read,admitPlan⟩ := eligible ok
  obtain ⟨c,selected⟩ := Option.isSome_iff_exists.mp (picked admitPlan)
  exact ⟨a,b,c,read,selected,scoped_selection selected⟩

-- When the caller's terms authorize this rule and it needs a scoped
-- number, it can be authorized with its unqualified operand instead.
-- This claims no equivalence between searches under different policies.
theorem ScopedPlan.replay {args : List String} {a b : Image} {f : Maps}
    (checked : ScopedPlan args a b f) {i first u v : Nat} {t : Point} {rule : Rule}
    (mem : t ∈ f i) (part : t.part = .law first rule u v)
    (permitted : NumberAdmission.ordinary args a i t)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    ∃ l file name,
      FileNumber.Witness args a.pool (atIndex a i) (atIndex b i) rule l file name ∧
      (∀ k ∈ FileNumber.previous rule name,
        k = "number:" ++ name ∨ k = "numeric-predicates" ∨ k ∈ args) ∧
      authorized (FileNumber.previous rule name) a.pool (atIndex a i) rule ∧
      FileNumber.independent (FileNumber.previous rule name) a.pool (atIndex a i) rule := by
  rcases checked.2 mem part only with ⟨l,file,name,w⟩ | ⟨absent,_⟩
  · exact ⟨l,file,name,w,w.replay⟩
  · simp [permitted] at absent

-- No global declaration means no contract on a built-in name, no
-- implicit order for a local and no receipt inferred through a write.
-- Every comparison in the selected plan has its own replayable grant.
theorem ScopedPlan.standalone {args : List String} {a b : Image} {f : Maps}
    (checked : ScopedPlan args a b f) (absent : "numeric-predicates" ∉ args)
    {i first u v : Nat} {t : Point} {rule : Rule}
    (mem : t ∈ f i) (part : t.part = .law first rule u v)
    (target : FileNumber.comparison rule) :
    let x := atIndex a i
    let y := atIndex b i
    ∃ l file name, FileNumber.Witness args a.pool x y rule l file name ∧
      let keep := FileNumber.terms rule file name
      FileNumber.declared args a.pool x rule = some keep ∧
      FileNumber.required b.pool y rule = some keep ∧
      keep ⊆ args ∧ "numeric-predicates" ∉ keep ∧
      FileNumber.permit keep a.pool x l = some (FileNumber.term file name) ∧
      FileNumber.permit keep b.pool y l = some (FileNumber.term file name) ∧
      FileNumber.aligned keep a.pool x y rule ∧ authorized keep a.pool x rule := by
  have only := FileNumber.needs_file (p := a.pool) (a := atIndex a i) absent target
  rcases checked.2 mem part only with ⟨l,file,name,w⟩ | ⟨_,_,_,valid⟩
  · rw [← checked.1]
    exact ⟨l,file,name,w,w.standalone only⟩
  · exact (absent valid.1).elim

end Site.Details

#print axioms Site.FileNumber.Witness.replay
#print axioms Site.FileNumber.Witness.standalone
#print axioms Site.FileNumber.Witness.exact_without_global
#print axioms Site.Exec.Stack.Composed.file_number
#print axioms Site.Details.scoped_selection
#print axioms Site.Details.scoped_dispatch
#print axioms Site.Details.scoped_inspect
#print axioms Site.Details.ScopedPlan.replay
#print axioms Site.Details.ScopedPlan.standalone
