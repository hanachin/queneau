import BodyInputs

/-! Six ordinary operations on mathematical integers imply the numeric
    site protocol. No hypothesis mentions agreement between two sends.
    In particular reversed operands and the Boolean sign test are
    handled by order laws, with no bound on the integer. -/
namespace Site.Exec.Stack.Arithmetic
open Flow Flow.Machine Source

variable {H : Type} {p : Pool} {vm : Runtime H}

def op (x y : Int) : Test → Bool
  | .zero => x == y
  | .negative => x < y
  | .positive => x > y

def pred (x : Int) : Test → Bool
  | .zero => x == 0
  | .negative => x < 0
  | .positive => x > 0

structure Builtins (p : Pool) (vm : Runtime H) : Prop where
  binary : ∀ t x y s,
    vm.primitive p (send t.op 1) (put (put s (.integer x)) (.integer y)) =
      .ok (put s (.bool (op x y t)))
  unary : ∀ t x s, vm.primitive p (send t.pred 0) (put s (.integer x)) =
      .ok (put s (.bool (pred x t)))

theorem sign (x : Int) (t : Test) :
    op x 0 t = compareZero (some (compare x 0)) t ∧
    op 0 x t = compareZero ((some (compare x 0)).map Ordering.swap) t ∧
    pred x t = predicate (some (compare x 0)) t := by
  have trichotomy := Int.lt_trichotomy x 0
  rcases trichotomy with neg | rfl | pos
  · have notPos : ¬0 < x := by omega
    have ne : x ≠ 0 := by omega
    cases t <;> simp [op,pred,compareZero,predicate,Int.compare_eq_ite_lt,neg,notPos,ne,Ne.symm ne]
  · cases t <;> decide
  · have notNeg : ¬x < 0 := by omega
    have ne : x ≠ 0 := by omega
    cases t <;> simp [op,pred,compareZero,predicate,Int.compare_eq_ite_lt,pos,notNeg,ne,Ne.symm ne]

private theorem effect {name : String} {n : Nat} {s t : State H} (log : History)
    (ok : vm.primitive p (send name n) s = .ok t) :
    scalar p vm (send name n) (.live s log) = .live t log := by
  have h : step p vm (send name n) s =
      (⟨send name n,s.stack,false⟩,Action.take 0 t) := by
    change ((⟨send name n,s.stack,false⟩ : Event),applyEffect (vm.primitive p (send name n) s)) = _
    rw [ok]
    rfl
  simp [scalar,h,record]

def integers : Nat → Prop := fun _ => False

theorem standard (ok : Builtins p vm) (rev : Bool) (t : Test) : Standard p vm integers rev t := by
  intro v typed base log
  cases v with
  | integer x =>
    refine ⟨⟨some (compare x 0),rfl,?_,?_⟩⟩
    · cases rev
      · simpa [boolean,(sign x t).1] using effect log (ok.binary t x 0 base)
      · simpa [boolean,(sign x t).2.1] using effect log (ok.binary t 0 x base)
    · let u := if rev then t.reverse else t
      exact (effect log (ok.unary u x base)).trans (by rw [(sign x u).2.2]; rfl)
  | _ => contradiction

end Site.Exec.Stack.Arithmetic
