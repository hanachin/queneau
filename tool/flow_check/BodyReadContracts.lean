import BodyReads

/-! Source-level assumptions are attached to names. Check the exact
    sequence on both sides before using those assumptions. In particular
    a condition on the last call is never inherited by its receiver. -/
namespace Site.Exec.Replay
open Flow Flow.Machine Site.Reads
variable {H : Type} {p : Pool} {a : Body} {vm : Runtime H} {q : Change}
  {args : List String} {m : Nat}

def ExcludesFalse (args : List String) (name : String) :=
  ("non-false:" ++ name) ∈ args ∨ ("truthy:" ++ name) ∈ args

structure Declarations (args : List String) (p : Pool) (a : Body) (vm : Runtime H) : Prop where
  memo : ∀ l name, callName p l = some name → ("unobserved-repeat:" ++ name) ∈ args →
    ExcludesFalse args name → Cached p vm l
  external : ∀ l r name, externalName p a l r = some name →
    ("pure:" ++ name) ∈ args → Stable p vm (.external l r)
  externalResult : ∀ l r name, externalName p a l r = some name →
    ("pure:" ++ name) ∈ args → ExcludesFalse args name → NotFalse p vm l
  method : ∀ l name, callName p l = some name → ("pure:" ++ name) ∈ args → Pure p vm l
  methodResult : ∀ l name, callName p l = some name →
    ("pure:" ++ name) ∈ args → ExcludesFalse args name → NotFalse p vm l

private theorem methods {ls : List Label} {names : List String}
    (ok : ls.mapM (callName p) = some names) :
    (∀ l ∈ ls, ∃ name ∈ names, callName p l = some name) ∧
    (ls = [] ∧ names = [] ∨ ∃ l name, ls.getLast? = some l ∧ names.getLast? = some name ∧
      callName p l = some name) := by
  induction ls generalizing names with
  | nil => simp [List.mapM_nil] at ok; simp [← ok]
  | cons l rest ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨name,found,other,lookup,rfl⟩ := ok
    obtain ⟨all,lastOne⟩ := ih lookup
    constructor
    · intro u mem
      rcases List.mem_cons.mp mem with rfl|inRest
      · exact ⟨name,by simp,found⟩
      · obtain ⟨n,h,g⟩ := all u inRest
        exact ⟨n,List.mem_cons_of_mem _ h,g⟩
    · right
      rcases lastOne with ⟨rfl,rfl⟩|⟨v,n,h,k,c⟩
      · exact ⟨l,name,rfl,rfl,found⟩
      · exact ⟨v,n,by simp [List.getLast?_cons,h],by simp [List.getLast?_cons,k],c⟩

private theorem externalRequest {l r : Label} {base : String} {prev : List String}
    (ok : (Input.external l r).request p a = some (base,prev)) :
    externalName p a l r = some base ∧ prev = [base] := by
  simp [Input.request,Option.bind_eq_some_iff] at ok
  obtain ⟨n,h,rfl,rfl⟩ := ok
  exact ⟨h,rfl⟩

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
  have post : ExcludesFalse args (names.getLast?.getD base) := by
    let c := Contract.mk (prev ++ names) (names.getLast?.getD base)
    have mem : c.post args ∈ args := List.contains_iff_mem.mp
      (declared _ (List.mem_append_right _ (List.mem_singleton_self _)))
    unfold Contract.post at mem
    split at mem
    · exact Or.inl mem
    · exact Or.inr mem
  obtain ⟨all,ending⟩ := methods found
  refine ⟨?_,?_,?_⟩
  · cases h : q.base with
    | self | «local» => trivial
    | external l r =>
      rw [h] at request
      obtain ⟨name,rfl⟩ := externalRequest request
      exact runtime.external _ _ _ name (pureNames base (by simp))
  · intro l h
    obtain ⟨n,k,f⟩ := all _ h
    exact runtime.method l n f (pureNames n (List.mem_append_right _ k))
  · intro noSlot
    rcases ending with ⟨empty,rfl⟩|⟨l,n,endOp,endName,k⟩
    · simp only [last,empty,List.getLast?_nil,Option.getD_none]
      cases b : q.base with
      | self =>
        simp [Input.request,b] at request
        obtain ⟨rfl,rfl⟩ := request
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

theorem declared (ok : q.permitted m args p a) (runtime : Declarations args p a vm) :
    Rules p vm q := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with pureRead|memo
  · exact .inl (pureDeclared pureRead runtime)
  · right
    simp only [Change.memoOK,Option.any_eq_true,memoRequired,List.all_cons,Bool.and_eq_true,
      List.contains_iff_mem] at memo
    obtain ⟨name,found,auth,post,_⟩ := memo
    have nf : ExcludesFalse args name := by
      unfold Contract.post at post
      split at post
      · exact .inl post
      · exact .inr post
    unfold Change.memoName at found
    split at found
    · rename_i e l h k
      exact ⟨e,l,h,k,runtime.memo l name found auth nf⟩
    · contradiction

end Site.Exec.Replay
