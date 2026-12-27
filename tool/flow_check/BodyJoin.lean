import BodySegments

/-! A common prefix may exit early at any number of tests. Both
    executions take the same edge. A taken edge must go directly to the
    join. Only the fallthrough path uses the equality for the two tails.
    This includes exceptions and interrupts during the common prefix. -/
namespace Site.Exec.Join
open Flow Flow.Machine

def exits (u v : Nat) (x y : Op) :=
  decide ((x.dest = none ∧ y.dest = none) ∨ (x.dest = some u ∧ y.dest = some v))

def check (a b : Body) (u v : Nat) :
    Nat → Nat → Nat → List Label → List Label → Bool
  | 0, i, j, ls, rs =>
    decide (ls ≠ [] ∧ rs ≠ []) &&
      straight a (active a u) u i ls && straight b (active b v) v j rs
  | n+1, i, j, l :: ls, k :: rs =>
    match fetch a i, fetch b j with
    | some x,some y =>
      decide (x.label = l ∧ y.label = l ∧ k = l ∧
        active a (nextPC x) = active a u ∧ active b (nextPC y) = active b v) &&
      exits u v x y && check a b u v n (nextPC x) (nextPC y) ls rs
    | _,_ => false
  | _,_,_,_,_ => false

variable {H : Type} {a b : Body} {p : Pool} {rt : Services H} {allow : Label → Bool}
  {r : Links} {u v i j n : Nat} {ls rs : List Label} {s : State H} {log : History}

theorem progress (valid : check a b u v n i j ls rs)
    (allowed : ls.all allow ∧ rs.all allow) (rows : Rows r (active a u) (active b v))
    (link : r u v) (eval : along p rt.vm ls (.live s log) = along p rt.vm rs (.live s log)) :
    Hop p rt a b r allow i j s log := by
  induction n generalizing i j ls rs s log with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at valid
    apply straight_progress (ls := ls.toArray) (rs := rs.toArray)
      (by simpa using valid.1.2) (by simpa using valid.2) (by simpa using valid.1.1)
      (by simpa using allowed) rows link
    simpa [Site.run,along,← Array.foldl_toList] using eval
  | succ n ih =>
    cases ls with
    | nil => cases valid
    | cons l ls =>
      cases rs with
      | nil => cases valid
      | cons k rs =>
        simp only [check] at valid
        split at valid
        · rename_i x y left right
          simp only [exits,Bool.and_eq_true,decide_eq_true_eq] at valid
          obtain ⟨⟨⟨hx,hy,eq,ax,ay⟩,dest⟩,tail⟩ := valid
          subst k
          simp only [List.all_cons,Bool.and_eq_true] at allowed
          have ax' : allow x.label := hx.symm ▸ allowed.1.1
          have ay' : allow y.label := hy.symm ▸ allowed.2.1
          cases go : (step p rt.vm l s).2 with
          | stop e =>
            refine ⟨1,1,_,_,by decide,by decide,.cons left ax' .nil,.cons right ay' .nil,?_⟩
            simp only [tick,left,right,hx,hy,go,action,ax,ay]
            exact .finish rows _ _
          | take k t =>
            let log' := record log (step p rt.vm l s).1
            by_cases direct : k == 0 ∧ x.dest = some u ∧ y.dest = some v
            · refine ⟨1,1,_,_,by decide,by decide,.cons left ax' .nil,.cons right ay' .nil,?_⟩
              simp only [tick,left,right,hx,hy,go,action,direct.1,if_true,direct.2.1,direct.2.2,
                Option.getD_some]
              exact .pc link
            · have fall : (if k == 0 then x.dest.getD (nextPC x) else nextPC x) = nextPC x ∧
                  (if k == 0 then y.dest.getD (nextPC y) else nextPC y) = nextPC y := by
                rcases dest with ⟨a₀,b₀⟩ | pair
                · simp [a₀,b₀]
                · simp [show ¬(k == 0) from fun h => direct ⟨h,pair⟩]
              change along _ _ ls (scalar _ _ l _) = along _ _ rs (scalar _ _ l _) at eval
              simp only [scalar,go] at eval
              obtain ⟨n₁,n₂,_,_,_,_,p₁,p₂,ok⟩ := ih tail ⟨allowed.1.2,allowed.2.2⟩ (s := t) (log := log') eval
              refine ⟨n₁+1,n₂+1,_,_,by omega,by omega,.cons left ax' ?_,.cons right ay' ?_,ok⟩
              · simp only [tick,left,hx,go,action,fall.1]
                exact p₁
              · simp only [tick,right,hy,go,action,fall.2]
                exact p₂
        · contradiction

end Site.Exec.Join
