import BodyPieceOps

/-! Evaluate a retained expression once, with an empty private stack.
    Use the frame rule to reinstate *any* number of earlier arguments.
    Local writes, external effects, exceptional exits and the exact
    interrupt history are taken from this evaluation. -/
namespace Site.Exec.Stack.Interpolation
open Flow Flow.Machine

variable {H : Type} {d : Strings H} {p : Pool} {vm : Runtime H} {q : Pieces.Change}

structure Laws (d : Strings H) (p : Pool) (vm : Runtime H) (q : Pieces.Change) : Prop
    extends Primitive d p vm q where
  stack : Operands.Primitives p vm
  hidden : ∀ xs, .dynamic xs ∈ selected q → ∀ l ∈ xs.toList, Hidden.Independent p vm l

theorem dynamic (ops : Laws d p vm q) {xs : Array Label} (used : .dynamic xs ∈ selected q)
    (good : Pieces.Part.valid p (.dynamic xs))
    {n : Nat} {m : Stream H} {x : Batch H} (base : holds d n m x) :
    holds d (n+1) (feed d p vm m (.evaluate xs)) (Site.run (scalar p vm) xs x) := by
  cases m with
  | stop r log =>
    change x = .stop r log at base
    subst x
    change Site.run _ _ _ = _
    unfold Site.run
    rw [← Array.foldl_toList]
    exact stopped p vm _ r log
  | live s log atoms =>
    obtain ⟨vs,rfl,rfl,rfl⟩ := base
    have size : Operands.height xs.toList.reverse = some 1 :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1
    let cleared := {s with stack := []}
    let tail := vs.reverse ++ s.stack
    have frame : Site.run (scalar p vm) xs (.live (Text.view s vs) log) =
        Hidden.extend tail (Site.run (scalar p vm) xs (.live cleared log)) :=
      Hidden.expression ops.stack size (ops.hidden xs used) cleared log tail
    rw [frame]
    simp only [feed]
    change holds _ _ (resume _ _ _ (Site.run _ _ (.live cleared log))) _
    cases go : Site.run (scalar p vm) xs (.live cleared log) with
    | stop => rfl
    | live t h =>
      obtain ⟨_,v,stack⟩ := Operands.result go ops.stack size
      change t.stack = [v] at stack
      rw [resume,stack]
      refine ⟨vs ++ [v],by simp,by simp,?_⟩
      simp [Hidden.extend,Hidden.save,tail,Text.view,stack]

theorem inputs (ops : Laws d p vm q) {a : Pieces.Part} (used : a ∈ selected q)
    (good : Pieces.Part.valid p a) {n : Nat} {m : Stream H} {x : Batch H}
    (base : holds d n m x) :
    holds d (n+1) (a.tokens.foldl (feed d p vm) m) (Site.run (scalar p vm) a.code x) := by
  cases a with
  | text l b =>
    rw [Pieces.Part.tokens,bytes]
    exact push base (literal ops.toPrimitive used good)
  | render l b =>
    rw [Pieces.Part.tokens,bytes]
    exact push base (render ops.toPrimitive used good)
  | array args l b =>
    rw [Pieces.Part.tokens,bytes]
    exact push base (array ops.toPrimitive used good)
  | dynamic xs => exact dynamic ops used good base

theorem observed (ops : Laws d p vm q) {args : List String}
    (ok : q.valid args p) : Pieces.Ready (scalar p vm) q := by
  simp only [Pieces.Change.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,count⟩,source⟩,target⟩,_⟩,_⟩,stream⟩ := ok
  refine ⟨stream,count,?_,model d p vm,empty d,?_,?_,?_⟩
  · intro xs h
    rw [h] at target
    simp [Pieces.Target.valid] at target
    exact target.1
  · intro a used n t x h
    apply inputs ops used _ h
    rcases List.mem_append.mp used with mem | mem
    · exact List.all_eq_true.mp source a mem
    · cases h : q.after with
      | duplicate => simp [h,Pieces.Target.parts] at mem
      | concat xs =>
        rw [h] at target mem
        exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp target).2 a mem
  · exact fun _ _ _ limit h => concat ops.toPrimitive limit h
  · intro l bs used x
    rw [used] at target
    simp [Pieces.Target.valid] at target
    change _ = finish d ((bs.map Pieces.Token.byte).foldl (feed d p vm) (start x))
    rw [bytes]
    exact duplicate ops.toPrimitive used target x

end Site.Exec.Stack.Interpolation
