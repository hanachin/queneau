import SiteIdentity
import BodyFallthrough

/-! Type a retained result, then compose any finite number of
    identity calls and untaken tests at their original word PCs.
    The type of a fresh object is observed *after* producing it. -/
namespace Site.Exec.SameValue
open Flow Flow.Machine Site.Identity

variable {H : Type} {args : List String} {p : Pool} {vm : Runtime H}
  {a b : Body} {x y u v m : Nat} {r : Links} {rt : Services H}
  {s : State H} {log : History} {allow : Label → Bool}

abbrev Heap (H : Type) := H → Nat → Option String

def classOf (p : Pool) (heap : Heap H) (h : H) (v : Value) : Option String :=
  match Identity.literal p v with
  | some k => some k
  | none => match v with
    | .ref i => if p.size ≤ i then heap h i else none
    | _ => none

theorem truth {heap : Heap H} {h : H} {k : String} {v : Value}
    (given : classOf p heap h v = some k) : Contracts.Return.truthy.info.ok v := by
  have nn : v ≠ .nil := by intro eq; subst v; contradiction
  have nf : v ≠ .bool false := by intro eq; subst v; contradiction
  simp [Contracts.Return.info,Facts.Info.ok,nn,nf]

def Top (p : Pool) (heap : Heap H) (k : String) (s : State H) :=
  ∃ v rest, s.stack = v :: rest ∧ classOf p heap s.world v = some k

-- Producers can throw, change locals, or mutate the world. On a
-- normal return only the class of the value on top is constrained.
def Yields (p : Pool) (vm : Runtime H) (heap : Heap H) (k : String) (l : Label) :=
  ∀ s n t, (step p vm l s).2 = .take n t → Top p heap k t

structure Protocol (args : List String) (p : Pool) (vm : Runtime H) where
  heap : Heap H
  allocated : ∀ l k, Identity.creates p l = some k → Yields p vm heap k l
  returned : ∀ l c, Identity.methodName p l = some c.name →
    c ∈ args.filterMap resultPair → Yields p vm heap c.type l
  identical : ∀ k c, Call.valid c args p k → ∀ s, Top p heap k s →
    Flow.Machine.advance p vm c.label s = (false,.take 0 s)

private theorem constant {l : Label} {z : Value} {n : Nat} {t : State H}
    (load : Methods.constant p l = some z) (go : (step p vm l s).2 = .take n t) :
    t.stack = z :: s.stack := by
  cases l
  simp only [Methods.constant] at load
  split at load <;> first
    | contradiction
    | cases Option.some.inj load; cases go; rfl
    | simp [step,Flow.Machine.advance,load] at go; obtain ⟨rfl,rfl⟩ := go; rfl

-- A scoped call has a postcondition only at its actual dispatch state.
-- Its selector alone never supplies a global class declaration.
def Delivery (d : Protocol args p vm) (q : Source) (l : Label) (s : State H) : Prop :=
  ∀ site, q.signature = some site → Signature.read p site.owner l = some site.base →
    Contract.mk q.type site.name ∈ args.filterMap resultPair →
    ∀ n t, (step p vm l s).2 = .take n t → Top p d.heap q.type t

def Ready (args : List String) (p : Pool) (vm : Runtime H) (s : State H) (c : Change) :=
  ∃ d : Protocol args p vm, Delivery d c.info c.load s

theorem basic {c : Change} (simple : c.info.signature.isNone)
    (data : Nonempty (Protocol args p vm)) : Ready args p vm s c := by
  obtain ⟨d⟩ := data
  exact ⟨d,fun _ hit => by simp [hit] at simple⟩

theorem produced (d : Protocol args p vm) {q : Source} {l : Label}
    (allowed : q.valid args p l) (s : State H) (delivery : Delivery d q l s) :
    ∀ n t, (step p vm l s).2 = .take n t → Top p d.heap q.type t := by
  unfold Source.valid at allowed
  split at allowed
  · obtain ⟨load,typed⟩ := of_decide_eq_true allowed
    intro n t go
    refine ⟨_,_,constant load go,?_⟩
    simp [classOf,typed]
  · exact d.allocated _ _ (of_decide_eq_true allowed) s
  · obtain ⟨named,_,law⟩ := of_decide_eq_true allowed
    exact delivery _ (by simp [Source.signature, *]) named law
  · obtain ⟨named,law⟩ := of_decide_eq_true allowed
    exact d.returned _ _ named law s

def permit (allow : Label → Bool) (q : Change) := q.old.all allow && q.new.all allow

-- No continuation can enter one of these instructions as part of this
-- proof. Other entries have their own validation against the same plan.
def route (a : Body) (endPC : Nat) : Nat → List Piece → Bool
  | x, [] => x == endPC
  | x, .test j :: rest =>
    Skip.checkPath a (x+3) x [j] && route a endPC (x+3) rest
  | x, .invoke c :: rest =>
    let op := Op.mk c.label x none
    decide (fetch a x = some op) && route a endPC (nextPC op) rest

def check (a b : Body) (r : Links) (x y u v : Nat) (q : Change) :=
  let l := Op.mk q.load x none
  let k := Op.mk q.load y none
  r u v && decide (fetch a x = some l ∧ fetch b y = some k ∧
    active a (nextPC l) = active a u ∧ active b (nextPC k) = active b v) &&
    route a u (nextPC l) q.left && route b v (nextPC k) q.right


theorem through (d : Protocol args p rt.vm) {k : String} {xs : List Piece}
    (code : route a u x xs) (pass : (xs.flatMap Piece.code).all allow)
    (valid : xs.all (Piece.valid args p k)) (top : Top p d.heap k s) (log : History) :
    ∃ n, Path p rt a allow n ⟨.pc x s,log⟩ ⟨.pc u s,log⟩ := by
  induction xs generalizing x with
  | nil =>
    simp [route] at code
    subst u
    exact ⟨0,.nil⟩
  | cons piece rest ih =>
    simp only [List.flatMap_cons,List.all_append,List.all_cons,Bool.and_eq_true] at pass valid
    cases piece with
    | test j =>
      obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp code
      obtain ⟨n,after⟩ := ih tail pass.2 valid.2
      obtain ⟨w,ws,stk,shape⟩ := top
      have allowed : Skip.letsThrough allow [j] := by
        simpa only [Skip.letsThrough,List.flatMap_cons,List.flatMap_nil,List.append_nil] using pass.1
      have good : Fallthrough.passes .truthy [j] := by
        simpa [Fallthrough.passes] using valid.1
      obtain ⟨m,first⟩ := Skip.through rt p s log test allowed good stk (truth shape)
      exact ⟨n+m,first.append after⟩
    | invoke c =>
      simp only [route,Bool.and_eq_true,decide_eq_true_eq] at code
      have allowed : allow c.label := by simpa [Piece.code] using pass.1
      have op := d.identical k c valid.1 s top
      obtain ⟨n,after⟩ := ih code.2 pass.2 valid.2
      refine ⟨n+1,.cons code.1 allowed ?_⟩
      simpa [tick,code.1,step,op,action,record] using after

theorem sound {q : Change} (closed : Closed r a b)
    (auth : q.permitted m args p) (ok : check a b r x y u v q) (pass : permit allow q)
    (ready : Ready args p rt.vm s q) (log : History) :
    Hop p rt a b r allow x y s log := by
  obtain ⟨d,delivery⟩ := ready
  simp only [Change.permitted,Bool.and_eq_true] at auth
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨edge,op,op',rows,rows'⟩,aCode⟩,bCode⟩ := ok
  simp only [permit,Change.old,Change.new,List.all_cons,Bool.and_eq_true] at pass
  cases go : (step p rt.vm q.load s).2 with
  | stop e =>
    refine ⟨1,1,_,_,by decide,by decide,.cons op pass.1.1 .nil,.cons op' pass.2.1 .nil,?_⟩
    simp only [tick,op,op',go,action,rows,rows']
    exact .finish (closed _ _ edge) _ _
  | take n t =>
    have top := produced d auth.1.1.2 s delivery n t go
    let hist := record log (step p rt.vm q.load s).1
    obtain ⟨i,left⟩ := through d aCode pass.1.2 auth.1.2 top hist
    obtain ⟨j,right⟩ := through d bCode pass.2.2 auth.2 top hist
    refine ⟨i+1,j+1,⟨.pc u t,hist⟩,⟨.pc v t,hist⟩,Nat.succ_pos _,Nat.succ_pos _,
      .cons op pass.1.1 ?_,.cons op' pass.2.1 ?_,.pc edge⟩
    · simpa [tick,op,go,action] using left
    · simpa [tick,op',go,action] using right

end Site.Exec.SameValue
