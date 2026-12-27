import BodyReads

/-! Source-level assumptions are attached to names. Check the exact
    sequence on both sides before using those assumptions. In particular
    a condition on the last call is never inherited by its receiver. -/
namespace Site.Exec.Replay
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {a : Body} {vm : Runtime H} {q : Change}
  {args : List String} {m : Nat}

structure Declarations (args : List String) (p : Pool) (a : Body) (vm : Runtime H) : Prop where
  capture : ∀ addr, ∃ f, ∀ l, capture? l = some addr → Loaded p vm l f
  memo : ∀ l name {need : Contracts.Return}, callName p l = some name → ("unobserved-repeat:" ++ name) ∈ args →
    postName need name args ∈ args → need ≠ .nonNil → Cached p vm l need
  external : ∀ l r name, externalName p a l r = some name →
    ("pure:" ++ name) ∈ args → Stable p vm (.external l r)
  externalResult : ∀ l r name {need : Contracts.Return}, externalName p a l r = some name →
    ("pure:" ++ name) ∈ args → postName need name args ∈ args → Post p vm l need
  method : ∀ l name, positional p l = some name → ("pure:" ++ name) ∈ args → Pure p vm l
  methodResult : ∀ l name {need : Contracts.Return}, positional p l = some name →
    ("pure:" ++ name) ∈ args → postName need name args ∈ args → Post p vm l need

private theorem argument {l : Label} (runtime : Declarations args p a vm) (ok : pushArg p l) :
    Arg p vm l := by
  rcases Bool.or_eq_true_iff.mp ok with direct | outer
  · exact basic_arg direct
  obtain ⟨addr,found⟩ := Option.isSome_iff_exists.mp outer
  obtain ⟨_,read⟩ := runtime.capture addr
  intro s log t hist success
  obtain ⟨v,_,eq,h⟩ := (read _ found _ _ _ _).mp success
  exact ⟨v,eq,h⟩

private theorem checkedMethods {ls : List Label} {names : List String} {n : Nat}
    (runtime : Declarations args p a vm) (ok : methods p n ls = some names)
    (auth : ∀ name ∈ names, ("pure:" ++ name) ∈ args) :
    Clean p vm n ls ∧
      (n = 0 ∧ ls = [] ∧ names = [] ∨ ∃ l name, ls.getLast? = some l ∧
        names.getLast? = some name ∧ positional p l = some name) := by
  induction ls generalizing names n with
  | nil =>
    by_cases empty : n = 0
    · subst n
      simp [methods] at ok
      exact ⟨.done,.inl ⟨rfl,rfl,ok⟩⟩
    · simp [methods,empty] at ok
  | cons l rest ih =>
    rw [methods] at ok
    split at ok
    · rename_i push
      obtain ⟨clean,ending⟩ := ih ok auth
      refine ⟨.arg (argument runtime push) clean,.inr ?_⟩
      rcases ending with ⟨bad,_⟩|⟨u,name,fin,val,key⟩
      · contradiction
      exact ⟨u,name,by simp [List.getLast?_cons,fin],val,key⟩
    · simp [Option.bind_eq_some_iff,guard] at ok
      obtain ⟨name,found,bound,other,lookup,rfl⟩ := ok
      obtain ⟨clean,ending⟩ := ih lookup fun k h => auth k (List.mem_cons_of_mem _ h)
      refine ⟨.call bound (runtime.method l name found (auth name (by simp))) clean,.inr ?_⟩
      rcases ending with ⟨_,rfl,rfl⟩|⟨u,n,fin,val,key⟩
      · exact ⟨l,name,rfl,rfl,found⟩
      exact ⟨u,n,by simp [List.getLast?_cons,fin],by simp [List.getLast?_cons,val],key⟩

private theorem externalRequest {l r : Label} {base : String} {prev : List String}
    (ok : (Input.external l r).request p a = some (base,prev)) :
    externalName p a l r = some base ∧ prev = [base] := by
  simp [Input.request,Option.bind_eq_some_iff] at ok
  obtain ⟨n,h,rfl,rfl⟩ := ok
  exact ⟨h,rfl⟩

private theorem stableBase {src : Input} {name : String} {prev : List String}
    (runtime : Declarations args p a vm) (request : src.request p a = some (name,prev))
    (allowed : ∀ n ∈ prev, ("pure:" ++ n) ∈ args) : Stable p vm src := by
  cases src with
  | self | «local» => trivial
  | captured l r =>
    simp [Input.request,Option.bind_eq_some_iff,guard] at request
    obtain ⟨addr,before,⟨after,_⟩,_⟩ := request
    obtain ⟨f,read⟩ := runtime.capture addr
    exact ⟨f,read _ before,read _ after⟩
  | external l r =>
    obtain ⟨key,rfl⟩ := externalRequest request
    exact runtime.external _ _ _ key (allowed name (by simp))

theorem declaredReceiver {r : Receiver} (allowed : r.permitted args p a)
    (runtime : Declarations args p a vm) :
    Stable p vm r.base ∧ Clean p vm 0 r.calls := by
  simp [Receiver.permitted,Receiver.names,Option.any_eq_true,Option.bind_eq_some_iff,
    List.all_eq_true] at allowed
  obtain ⟨_,_,⟨_,prev,request,names,found,rfl⟩,permit⟩ := allowed
  exact ⟨stableBase runtime request (fun n h => permit n (List.mem_append_left _ h)),
    (checkedMethods runtime found (fun n h => permit n (List.mem_append_right _ h))).1⟩

private theorem pureDeclared (ok : q.pureOK args p a) (runtime : Declarations args p a vm) :
    PurePath p vm q := by
  simp only [Change.pureOK,Option.any_eq_true] at ok
  obtain ⟨c,contract,required⟩ := ok
  simp [Change.contract,Option.bind_eq_some_iff,guard] at contract
  obtain ⟨names,found,base,prev,request,nonempty,rfl⟩ := contract
  have declared := List.all_eq_true.mp required
  have pureNames : ∀ n ∈ prev ++ names, ("pure:" ++ n) ∈ args := by
    intro n h
    apply List.contains_iff_mem.mp
    apply declared
    exact List.mem_append_left _ (List.mem_map.mpr ⟨n,h,rfl⟩)
  have post : postName q.post (names.getLast?.getD base) args ∈ args :=
    List.contains_iff_mem.mp (declared _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨clean,ending⟩ := checkedMethods runtime found fun n h => pureNames n (List.mem_append_right _ h)
  refine ⟨stableBase runtime request (fun n h => pureNames n (List.mem_append_left _ h)),clean,?_⟩
  · intro noSlot
    rcases ending with ⟨_,empty,rfl⟩|⟨l,n,endOp,endName,k⟩
    · simp only [last,empty,List.getLast?_nil,Option.getD_none]
      cases b : q.base with
      | self =>
        simp [Input.request,b] at request
        obtain ⟨rfl,rfl⟩ := request
        contradiction
      | captured =>
        simp [Input.request,b,Option.bind_eq_some_iff,guard] at request
        obtain ⟨_,_,_,rfl,rfl⟩ := request
        contradiction
      | «local» => simp [slot,empty,b] at noSlot
      | external l r =>
        rw [b] at request
        obtain ⟨name,rfl⟩ := externalRequest request
        exact runtime.externalResult _ _ _ name (pureNames base (by simp)) post
    · rw [endName] at post
      rw [last,endOp]
      have mem : n ∈ names := List.mem_of_getLast? endName
      exact runtime.methodResult _ _ k (pureNames n (List.mem_append_right _ mem)) post

theorem declared (ok : q.permitted m args p a) (runtime : Declarations args p a vm)
    (operators : Pred.Rules p vm q.filters) : Rules p vm q := by
  have core := (Bool.and_eq_true_iff.mp ok).1
  refine ⟨operators,?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp core).2 with pureRead|memo
    · exact .inl (pureDeclared pureRead runtime)
    right
    simp only [Change.memoOK,Option.any_eq_true,memoRequired,List.all_cons,Bool.and_eq_true,
      List.contains_iff_mem] at memo
    obtain ⟨noFalse,name,found,auth,post,_⟩ := memo
    unfold Change.memoName at found
    split at found
    · rename_i e l h k
      have reject : q.post ≠ .nonNil := by
        cases permit : q.allowFalse <;> cases strength : q.strong <;>
          simp [Change.post,permit,strength] at noFalse ⊢
      exact ⟨e,l,h,k,runtime.memo l name found auth post reject⟩
    · contradiction
  · intro g mem
    have verified := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 g mem
    have tests := (Bool.and_eq_true_iff.mp verified).1
    refine ⟨pureDeclared (Bool.and_eq_true_iff.mp verified).2 runtime,?_⟩
    intro after
    cases after <;> cases a : g.post <;> cases r : g.reload <;>
      simp [Gate.jump,Gate.read,Change.onFallthrough,a,r] at tests ⊢ <;> rfl

end Site.Exec.Replay
