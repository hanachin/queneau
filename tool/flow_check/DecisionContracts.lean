import DecisionSite
import BodyReadContracts

/-! Relate the contracts named by the user to every instruction of a
    checked decision table. This proof requires no hypothesis about
    the route selected by the search. Local value requirements and
    poll observations remain separate. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Stack

structure Declarations (args : List String) (p : Pool) (a : Body) (vm : Runtime H) : Prop where
  reads : Replay.Declarations args p a vm
  answers : ∀ src : Answer.Source, src.allowed args p → Answer.Returns p vm src
  results : ∀ op name post, (Predicate.Source.returned op name post).permitted 4096 args p →
    Pred.Promises p vm (.returned op name post)
  calls : ∀ q : NilCall, q.legal args p → q.promise p vm

variable {H : Type} {vm : Runtime H} {p : Pool} {args : List String} {a b : Body}
  {ma mb da db : List Nat} {i j x y : Nat} {r : Links} {d : Cut} {c : Cell}

private theorem gateRules {g : Input} (decl : Declarations args p a vm)
    (ok : g.legal args p a) : g.requires p vm ∧
    (∀ q, g.repeated = some q → Replay.Rules p vm q) ∧ StableReads p vm g := by
  cases g with
  | any | load => simp [Input.requires,Input.repeated,StableReads,Input.unrestricted]
  | boolean src =>
    exact ⟨decl.answers src ok,by simp [Input.repeated,StableReads,Input.unrestricted]⟩
  | call op name post =>
    exact ⟨decl.results op name post ok,by simp [Input.repeated,StableReads,Input.unrestricted]⟩
  | reread q laws =>
    have key : repeatLaws args p a q = some laws := beq_iff_eq.mp ok
    have permit := key
    simp [repeatLaws,Option.bind_eq_some_iff,guard] at permit
    obtain ⟨⟨filters,_,_,_,_,_,permitted⟩,_⟩ := permit
    refine ⟨trivial,?_,by simp [StableReads,Input.unrestricted]⟩
    intro other hit
    cases hit
    exact Replay.declared permitted decl.reads (by simp [Pred.Rules,filters])
  | stable receiver names =>
    have key : stableLaws args p a receiver = some names := beq_iff_eq.mp ok
    simp [stableLaws,Option.bind_eq_some_iff,guard] at key
    refine ⟨trivial,by simp [Input.repeated],?_⟩
    intro other hit
    cases hit
    exact Replay.declaredReceiver key.1 decl.reads

private theorem cellRules {where_ : Body} (decl : Declarations args p a vm)
    (ok : valid args p where_ ma da c) : promise p vm c := by
  constructor
  · intro u isTest
    simp only [valid,isTest,Bool.and_eq_true] at ok
    exact decl.answers (.operator u) ok.2.2
  · intro q isSend
    simp only [valid,isSend,Bool.and_eq_true] at ok
    exact decl.calls q ok.2.2

theorem declared (decl : Declarations args p a vm)
    (ok : check args p a b ma mb da db r x y i j d) : d.rules p vm := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨legal,_⟩,_⟩,_⟩,_⟩,paths⟩ := ok
  obtain ⟨gate,reads⟩ := gateRules decl legal
  have cells : ∀ c ∈ d.used, promise p vm c := by
    intro c mem
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨t,hit,member⟩ := List.mem_flatMap.mp left
      have good := List.all_eq_true.mp paths _ hit
      simp only [Path.check,verified,Bool.and_eq_true] at good
      exact cellRules decl (List.all_eq_true.mp good.1.2.1.1 c member)
    · obtain ⟨t,hit,member⟩ := List.mem_flatMap.mp right
      have good := List.all_eq_true.mp paths _ hit
      simp only [Path.check,verified,Bool.and_eq_true] at good
      exact cellRules decl (List.all_eq_true.mp good.1.2.2.1 c member)
  exact ⟨⟨gate,fun c h => (cells c h).1,fun c h => (cells c h).2⟩,reads⟩

end Site.Exec.Decision
