import BodyGuard
import BodyText
import BodyBranches
import BodyJoin
import BodyShortCircuit
import BodyTerminal
import BodyIdentity
import BodyRepeat
import DecisionReplay
import HoistContract

/-! Validate an entire ISeq against the two uncollapsed bodies. Each
    point is checked independently. The search algorithm is not trusted
    to have found a correct partition or a correct relocation. -/
namespace Site.Exec
open Flow Flow.Machine

variable {H : Type} {p : Pool} {rt : Services H} {s : State H} {log : History}
  {m : Nat} {args : List String} {a b : Body} {plan : Plan}

def Local (p : Pool) (vm : Runtime H) (s : State H) (log : History) : Rule → Prop
  | .number _ t => Numeric p vm t s log
  | .orderTest q => OrderedTest p vm q s log
  | .reversed l _ t => Reversed p vm l t s log
  | .exception _ n => Nonempty (Factory p vm n s log)
  | .leading l v w => Text.lead p vm l v w (.live s log)
  | .trailing v l w => Text.trail p vm v l w (.live s log)
  | other => Ready (scalar p vm) (.live s log) other

-- Exactly the original exchange at this entry, followed by the
-- numeric law only at the normal exit of its operand. Each repeated
-- visit supplies its own state. There is no premise about a middle file.
theorem orderTest_iff {vm : Runtime H} {q : OrderTest} :
    Local p vm s log (.orderTest q) ↔
      Local p vm s log (.exchange q.swap) ∧
      ∀ u h, run (scalar p vm) q.expression (.live s log) = .live u h →
        Local p vm u h (.number #[q.call] q.test) := by
  simp [Local,OrderedTest,Ready,OrderTest.swap,Series.links,Substitution.code,Site.run]

theorem local_sound {vm : Runtime H} {full : Rule} (h : Local p vm s log full) :
    run (scalar p vm) (core full).old (.live s log) =
    run (scalar p vm) (core full).new (.live s log) := by
  cases full with
  | number => exact Site.local_sound _ _ (.number #[] _) (numeric h)
  | reversed => exact Site.local_sound _ _ (.reversed _ _ _) (reversed h)
  | exception =>
    obtain ⟨d⟩ := h
    obtain ⟨_,_,left,right⟩ := factory d
    exact left.trans right.symm
  | leading => exact Text.leading h
  | trailing => exact Text.trailing h
  | interpolation => exact Site.local_sound _ _ (.interpolation _) h
  | offset => exact Site.local_sound _ _ (.offset _) h
  | exchange => exact Site.local_sound _ _ (.exchange _) h
  | orderTest => exact Site.local_sound _ _ (.orderTest _) (orderTest h)
  | aliasRead => exact Site.local_sound _ _ (.aliasRead _ _) h
  | slice => exact Site.local_sound _ _ (.slice _) h

-- Only obligations on actual entries to changed intervals. Repeated
-- visits quantify over fresh states. An unreachable arm imposes none.
def Need (args : List String) (p : Pool) (vm : Runtime H) (s : State H) (log : History) :
    Part → Prop
  | .law _ full _ _ => Local p vm s log full
  | .pick q .. => q.Same p vm s log
  | .decision d .. => d.Ready p vm s
  | .hoist q => q.Ready p vm s
  | .read c .. => Replay.Ready p vm c s
  | .identity c _ _ => SameValue.Ready args p vm s c
  | .skip c _ _ => Skip.need p vm c
  | .observed c _ _ => Pred.Requires p vm c
  | .guard _ g h _ _ => Region.pre args p vm g h s
  | _ => True

def Conditions (args : List String) (p : Pool) (rt : Services H) (a : Body)
    (plan : Plan) (start : Cursor H) : Prop :=
  ∀ t ∈ plan, ∀ s log, Reaches p rt a start ⟨.pc t.x s,log⟩ → Need args p rt.vm s log t.part

-- Only offsets whose meaning the word machine supports. In particular
-- a case dispatch has an additional set of edges stored in a hash.
def supported (op : Op) : Bool :=
  if op.dest.isSome then
    ["jump","branchif","branchunless","branchnil"].contains op.label.opcode && op.label.operands.isEmpty
  else !["opt_case_dispatch","checked-value","checked-site"].contains op.label.opcode

def sharedPrefix : Rule → Nat
  | .aliasRead (.method q) _ => if q.guarded then 1 + q.guards.length else 0
  | _ => 0

def checkUsing (left right : Nat → Option Op) (m : Nat) (args : List String) (p : Pool) (a b : Body) (r : Links)
    (t : Point) : Bool :=
  match t.part with
  | .pick .. | .decision .. | .hoist .. => false -- depends on explicitly projected observations
  | .terminal e => Terminal.check a b r t.x t.y e
  | .endPC => t.x == a.size && t.y == b.size && (left t.x).isNone && (right t.y).isNone
  | .same =>
    match left t.x, right t.y with
    | some x,some y =>
      supported x && supported y && decide (x.label = y.label) && targets r x.dest y.dest &&
        r (nextPC x) (nextPC y)
    | _,_ => false
  | .law first full u v =>
    let rule := core full
    decide (full.mode ∈ modes m args) && FileNumber.aligned args p a b full &&
      authorized args p a full &&
      straight a (active a u) t.x first (setup full).toList &&
      r u v && Join.check a b u v (sharedPrefix rule) t.x t.y rule.old.toList rule.new.toList
  | .read c i j u v => c.permitted m args p a && Replay.check a b r t.x t.y i j u v c
  | .identity c u v => c.permitted m args p && SameValue.check a b r t.x t.y u v c
  | .skip c u v => c.permitted m args p && Skip.check a b r t.x t.y u v c
  | .observed c i j => c.permitted m args p && Pred.check a b r t.x t.y i j c
  | .guard kind g h u v => Guard.allowed m kind && Region.check args p a b r kind g h t.x t.y u v

abbrev checkPoint (m : Nat) (args : List String) (p : Pool) (a b : Body) :=
  checkUsing (fetch a) (fetch b) m args p a b

-- Tie each conditional rule to its own family and actual producer.
def Permitted (m : Nat) (args : List String) (p : Pool) (a : Body) (t : Point) : Prop :=
  match t.part with
  | .law first full u _ => full.mode ∈ modes m args ∧ authorized args p a full ∧
      straight a (active a u) t.x first (setup full).toList
  | .pick .. | .decision .. | .hoist .. => False
  | .read c .. => c.permitted m args p a
  | .identity c _ _ => c.permitted m args p
  | .skip c _ _ => c.permitted m args p
  | .observed c _ _ => c.permitted m args p
  | .guard kind g h _ _ => Guard.allowed m kind ∧ Guard.Agrees args p g h kind
  | _ => True

-- This check is shared by the ordinary, projected and mixed routes.
-- It takes the two actual bodies, before any synthetic law is executed.
theorem file_number_at {t : Point} {r : Links} {first u v : Nat} {rule : Rule}
    (ok : checkPoint m args p a b r t)
    (part : t.part = .law first rule u v)
    (only : FileNumber.independent args p a rule = false) :
    ∃ l file name, FileNumber.Witness args p a b rule l file name := by
  simp only [checkPoint,checkUsing,part,Bool.and_eq_true] at ok
  exact FileNumber.checked ok.1.1.1.2 ok.1.1.1.1.2 only

theorem permitted {t : Point} {r : Links} (ok : checkPoint m args p a b r t) :
    Permitted m args p a t := by
  obtain ⟨i,j,part⟩ := t
  cases part <;> simp only [checkPoint,checkUsing,Permitted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok ⊢
  · exact ⟨ok.1.1.1.1.1,ok.1.1.1.2,ok.1.1.2⟩
  · refine ⟨ok.1,?_⟩
    have h := ok.2
    unfold Region.check at h
    split at h
    · contradiction
    rename_i q _
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1.1.1]
    exact ⟨_,q.proof⟩
  · exact ok.1
  · exact ok.1
  · exact ok.1
  · exact ok.1
  all_goals contradiction

-- Only common instructions can switch to an explicit method frame.
-- Reject a routing policy at a visit if it would intercept a primitive
-- used in that local proof, including calls on the other side.
def localOnly (allow : Label → Bool) : Part → Bool
  | .law _ full _ _ => (core full).old.toList.all allow && (core full).new.toList.all allow
  | .terminal e => allow (plain "leave" e)
  | .pick q .. => q.first.all allow && q.again.all allow
  | .decision d .. => d.labelsOK allow
  | .hoist q => q.labels.all allow
  | .read c .. => Replay.permits allow c
  | .identity c _ _ => SameValue.permit allow c
  | .skip c _ _ => Skip.permits allow c
  | .observed c _ _ => Pred.permits allow c
  | .guard _ g h _ _ => Region.permitted allow g && Region.permitted allow h
  | _ => true

private theorem always (d : Decision.Cut) : d.labelsOK (fun _ => true) := by
  simp only [Decision.Cut.labelsOK,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨fun _ _ => trivial,fun _ _ => trivial⟩,?_⟩
  intro c _
  cases c.action <;> rfl

theorem unrestricted (part : Part) : localOnly (fun _ => true) part := by
  cases part <;> simp [localOnly,always,Region.permitted,Replay.permits,Replay.Chain.permits,
    Skip.permits,Skip.letsThrough,
    SameValue.permit,Pred.permits,Pred.localOps]

theorem point {allow : Label → Bool} {t : Point} {r : Links} (closed : Closed r a b)
    (ok : checkPoint m args p a b r t) (need : Need args p rt.vm s log t.part) :
    localOnly allow t.part → Transit p rt a b r allow t.x t.y s log := by
  intro pass
  obtain ⟨i,j,part⟩ := t
  cases part <;> simp only [checkPoint,checkUsing,Need,Bool.and_eq_true,decide_eq_true_eq,localOnly] at ok need pass
  · split at ok
    · rename_i x y hx hy
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .shared hx hy ok.1.1.2 ok.1.2 ok.2
    · contradiction
  · simp only [Option.isNone_iff_eq_none] at ok
    exact .missing ok.1.2 ok.2
  · exact .localSteps (Terminal.sound ok pass s log)
  · refine .localSteps (Join.progress ok.2 pass (closed _ _ ok.1.2) ok.1.2 ?_)
    simpa only [along,Site.run,← Array.foldl_toList] using local_sound need
  · exact .localSteps (Region.sound closed ok.2 pass need log)
  · exact .localSteps (Replay.sound closed ok.2 pass need log)
  · exact .localSteps (Skip.sound closed ok.1 ok.2 pass need s log)
  · exact .localSteps (Pred.sound closed ok.1 ok.2 pass need s log)
  · exact .localSteps (SameValue.sound closed ok.1 ok.2 pass need log)
  all_goals contradiction

def validate (m : Nat) (args : List String) (p : Pool) (a b : Body) (plan : Plan) :=
  frameCheck a b plan && protectedPCs a b plan &&
    plan.all (checkPoint m args p a b (link plan))

-- The declaration is static. The operational conclusion ranges over
-- arbitrary initial states and services meeting the per-visit contracts.
structure Verified (m : Nat) (args : List String) (p : Pool) (a b : Body) (plan : Plan) : Prop where
  checked : validate m args p a b plan
  main : link plan 0 0
  arity : (entries a).length = (entries b).length
  optional : ∀ xy ∈ (entries a).zip (entries b), link plan xy.1 xy.2
  permissions : ∀ t ∈ plan, Permitted m args p a t
  run : ∀ {H : Type} (rt : Services H) (x y : Nat), link plan x y →
    ∀ (s : State H) log, Conditions args p rt a plan ⟨.pc x s,log⟩ →
      Cofinal p rt a b (link plan) ⟨.pc x s,log⟩ ⟨.pc y s,log⟩

theorem sound (ok : validate m args p a b plan) : Verified m args p a b plan := by
  have checked := ok
  simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨start,len,opt⟩ := inputs ok.1.1
  have hs := closed ok.1.2
  refine ⟨checked,start,len,opt,fun t h => permitted (ok.2 t h),?_⟩
  intro H rt x y link s log conditions
  apply cofinal (.pc link)
  intro i j reach eq
  cases eq with
  | done => exact .one .done
  | trap rows => exact .one (trapping p rt hs rows _ _ _)
  | pc same =>
    obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp same
    exact (point hs (ok.2 t mem) (conditions t mem _ _ reach) (unrestricted _)).progress hs

theorem Verified.agreement (cert : Verified m args p a b plan)
    (need : Conditions args p rt a plan ⟨.pc 0 s,log⟩) :
    Agreement p rt a b ⟨.pc 0 s,log⟩ ⟨.pc 0 s,log⟩ :=
  (cert.run rt _ _ cert.main s log need).agreement

theorem Verified.argument (cert : Verified m args p a b plan) {x y : Nat}
    (entry : (x,y) ∈ (entries a).zip (entries b))
    (need : Conditions args p rt a plan ⟨.pc x s,log⟩) :
    Agreement p rt a b ⟨.pc x s,log⟩ ⟨.pc y s,log⟩ :=
  (cert.run rt x y (cert.optional _ entry) s log need).agreement

end Site.Exec
