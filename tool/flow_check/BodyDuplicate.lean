import BodyHidden
import BodyStringSources

/-! A mutable prefix may be a separate value from the literal saved
    by interpolation. The duplication is private and infallible. The
    dynamic expression may still have effects, including exceptions. -/
namespace Site.Exec.Stack.Duplicate
open Flow Flow.Machine Operands

variable {H : Type} {p : Pool} {vm : Runtime H} {d : Text.Strings H}
  {l : Label} {xs : Array Label} {tail : Option Label} {s : State H} {src : Strings.Source}

def inspect (p : Pool) (l : Label) (xs : Array Label) (tail : Option Label) :
    Option Strings.Source := do
  let ⟨"dupstring",_,[.word _]⟩ := l | none
  Strings.inspect p (literalPart l) xs tail

def Private (d : Text.Strings H) (p : Pool) (vm : Runtime H) (l : Label) :=
  ∀ v a, Text.constant p (literalPart l) = some (v,a) → ∀ s, ∃ u,
    vm.primitive p l s = .ok (put s u) ∧ ∀ h, d.read h u = some a

-- A copy kept stable across arbitrary calls also suffices when the
-- literal is consumed right away, as in the previous trailing rule.
theorem immediate (cp : l.opcode = "dupstring" → Private d p vm l) :
    Text.SuffixCopy d p vm l := by
  intro dup v a literal s
  obtain ⟨u,made,read⟩ := cp dup v a literal s
  exact ⟨u,made,read _⟩

private theorem prepared {n e : Nat} {v : Value} {a : Bytes}
    (rules : Strings.Standard d p vm) (finish : Text.Finish d p vm tail)
    (last : Text.End p tail) (found : Text.constant p (literalPart (word "dupstring" n e)) = some (v,a))
    (size : height xs.toList.reverse = some 1)
    (producer : Strings.identify xs.toList.reverse = some src)
    (typed : Strings.Supplies d p vm s src) (privateCopy : Private d p vm (word "dupstring" n e))
    (ops : ∀ cmd ∈ xs.toList, Hidden.Independent p vm cmd) (log : History) :
    Text.lead p vm (word "dupstring" n e) xs tail (.live s log) := by
  let l := word "dupstring" n e
  obtain ⟨syntaxOk,_,push⟩ := Text.push_literal found
  obtain ⟨u,dup,read⟩ := privateCopy _ _ found s
  let base := {s with stack := []}
  have orig : Site.run (scalar p vm) #[l] (.live s log) =
      .live (Hidden.save base (u::s.stack)) log := by
    change scalar p vm l (.live s log) = .live (put s u) log
    have basic : Flow.Machine.advance p vm l s = (false,applyEffect (vm.primitive p l s)) := rfl
    simp only [scalar,step,basic,show vm.primitive p l s = _ from dup]
    rfl
  have copy : Site.run (scalar p vm) #[literalPart l] (.live s log) =
      .live (Hidden.save base (v::s.stack)) log := push vm s log
  refine ⟨a,syntaxOk,?_⟩
  rw [Site.append,Site.append _ #[literalPart l],orig,copy,
    Hidden.expression rules.stack size ops base log,
    Hidden.expression rules.stack size ops base log]
  cases out : Site.run (scalar p vm) xs (.live base log) with
  | stop e h => exact .inl ⟨e,h,rfl,rfl⟩
  | live t h =>
    obtain ⟨done,w,stack⟩ := Operands.result out rules.stack size
    have given : Strings.Supplies d p vm base src := by cases src <;> exact typed
    obtain ⟨b,right⟩ := Option.isSome_iff_exists.mp (Strings.returned producer given done stack)
    let final := {t with stack := s.stack}
    have eq : ∀ z, Hidden.extend (z::s.stack) (.live t h) =
        .live (put (put final z) w) h := by
      intro z
      simp [Hidden.extend,Hidden.save,stack,base,put,final]
    have left : d.read final.world u = some a := read _
    have copied : d.read final.world v = some a := rules.constants _ v a found _
    change d.read final.world w = some b at right
    rw [eq,eq]
    refine .inr ⟨d,final,h,b,⟨[u,w],by simp [List.mapM_cons,left,right],rfl⟩,
      ⟨[v,w],by simp [List.mapM_cons,copied,right],rfl⟩,?_⟩
    cases tail <;> exact Text.completed rules.strings rules.constants last finish left copied right h

theorem established (rules : Strings.Standard d p vm) (finish : Text.Finish d p vm tail)
    (cert : inspect p l xs tail = some src) (typed : Strings.Supplies d p vm s src)
    (privateCopy : Private d p vm l) (ops : ∀ cmd ∈ xs.toList, Hidden.Independent p vm cmd)
    (log : History) : Text.lead p vm l xs tail (.live s log) := by
  unfold inspect at cert
  split at cert
  · simp [Strings.inspect,guard,Option.bind_eq_some_iff] at cert
    obtain ⟨⟨valid,last⟩,size,producer⟩ := cert
    obtain ⟨⟨v,a⟩,found⟩ := Option.isSome_iff_exists.mp valid
    exact prepared rules finish last found size producer typed privateCopy ops log
  · contradiction

end Site.Exec.Stack.Duplicate
