import Std

/-! Deterministic machines may take different numbers of steps between
    observations. Require unbounded progress in both time coordinates. -/
namespace Site.Exec

variable {T : Type} {left right : T → T} {rel : T → T → Prop} {x y : T}

def walk (move : T → T) : Nat → T → T
  | 0, x => x
  | n+1, x => walk move n (move x)

theorem walk_add (move : T → T) (i j : Nat) (x : T) :
    walk move (i+j) x = walk move j (walk move i x) := by
  induction i generalizing x with
  | zero => simp [walk]
  | succ i ih => rw [Nat.succ_add,walk,ih]; rfl

def Sync (left right : T → T) (rel : T → T → Prop) (x y : T) :=
  ∀ k, ∃ n m, k ≤ n ∧ k ≤ m ∧ rel (walk left n x) (walk right m y)

theorem synchronize (start : rel x y)
    (step : ∀ i j, (∃ k, walk left k x = i) → rel i j →
      ∃ u v, 0 < u ∧ 0 < v ∧ rel (walk left u i) (walk right v j)) :
    Sync left right rel x y := by
  intro k
  induction k with
  | zero => exact ⟨0,0,Nat.le_refl _,Nat.le_refl _,start⟩
  | succ k ih =>
    obtain ⟨n,m,hn,hm,eq⟩ := ih
    obtain ⟨u,v,hu,hv,aligned⟩ := step _ _ ⟨n,rfl⟩ eq
    refine ⟨n+u,m+v,by omega,by omega,?_⟩
    rw [walk_add,walk_add]
    exact aligned

private theorem later {f : T → T} {z : T} (stop : f z = z) {n m : Nat} (le : n ≤ m)
    (eq : walk f n x = z) : walk f m x = z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [walk_add,eq]
  clear le
  induction k <;> simp [walk, *]

theorem Sync.returns (h : Sync left right rel x y) (z : T)
    (l : left z = z) (r : right z = z)
    (same : ∀ a b, rel a b → (a = z ↔ b = z)) :
    (∃ n, walk left n x = z) ↔ (∃ m, walk right m y = z) := by
  constructor
  · rintro ⟨k,stop⟩
    obtain ⟨n,m,hn,_,link⟩ := h k
    exact ⟨m,(same _ _ link).mp (later l hn stop)⟩
  · rintro ⟨k,stop⟩
    obtain ⟨n,m,_,hm,link⟩ := h k
    exact ⟨n,(same _ _ link).mpr (later r hm stop)⟩

private theorem grows {E : Type} {f : T → T} {events : T → List E}
    (more : ∀ x, events x <:+ events (f x)) (x : T) {n m : Nat} (le : n ≤ m) :
    events (walk f n x) <:+ events (walk f m x) := by
  induction le with
  | refl => exact List.suffix_rfl
  | @step k _ ih =>
    rw [walk_add f k 1]
    exact ih.trans (more _)

theorem Sync.observes {E : Type} (h : Sync left right rel x y) (history : T → List E)
    (l : ∀ a, history a <:+ history (left a)) (r : ∀ a, history a <:+ history (right a))
    (same : ∀ a b, rel a b → history a = history b) (events : List E) :
    (∃ n, events.reverse <:+ history (walk left n x)) ↔
    (∃ m, events.reverse <:+ history (walk right m y)) := by
  constructor
  · rintro ⟨k,pre⟩
    obtain ⟨n,m,hn,_,link⟩ := h k
    refine ⟨m,?_⟩
    rw [← same _ _ link]
    exact pre.trans (grows l _ hn)
  · rintro ⟨k,pre⟩
    obtain ⟨n,m,_,hm,link⟩ := h k
    refine ⟨n,?_⟩
    rw [same _ _ link]
    exact pre.trans (grows r _ hm)

end Site.Exec
