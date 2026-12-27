import BranchPlans
import JumpSimulation

/-! A check over a complete body yields a frame map and a certified
    step at every related PC. Code in a proposed gap is immaterial
    only once every possible entry has been linked to an allowed PC. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Jumps

structure Checked (d : Policy) (a b : Body) (w : Plan) (ma mb : List Nat) : Prop where
  ok : check d a b w ma mb

variable {d : Policy} {a b : Body} {w : Plan} {ma mb : List Nat}

theorem Checked.facts (c : Checked d a b w ma mb) :
    (frameCheck a b w ∧ protectedPCs a b w) ∧
    (∀ pc ∈ ma, leftMark a pc) ∧ (∀ pc ∈ mb, rightMark d.args b pc) ∧
    ∀ t ∈ w, separate w t ∧ row d a b ma mb (due a true w ma) (due b false w mb) (link w) t := by
  have h := c.ok
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,start⟩,rows⟩,separate⟩,_⟩,_⟩,_⟩,lhs⟩,rhs⟩,each⟩ := h
  exact ⟨⟨start,rows⟩,lhs,rhs,fun t mem => ⟨separate t mem,each t mem⟩⟩

theorem Checked.links_eq (c : Checked d a b w ma mb) : links w = link w := by
  have h := (inputs c.facts.1.1).1
  cases w with
  | nil => simp [link] at h
  | cons => rfl

theorem Checked.frames (c : Checked d a b w ma mb) : FrameMap a b w := by
  have h := inputs c.facts.1.1
  constructor
  · rw [c.links_eq]; exact h.1
  · rw [c.links_eq]; exact h.2
  · rw [c.links_eq]; exact Exec.closed c.facts.1.2
  · exact same_signature c.facts.1.1

-- No linked point can land inside the claimed interval. In particular
-- the starting PCs in the optional argument table have this property.
theorem Checked.outside (c : Checked d a b w ma mb)
    {t : Point} (mem : t ∈ w) (test : fork t.part)
    {u v x y : Nat} (ends : stopsAt t.part = some (u,v)) (h : links w x y) :
    (x ≤ t.x ∨ u ≤ x) ∧ (y ≤ t.y ∨ v ≤ y) := by
  have good := (c.facts.2.2.2 t mem).1
  simp only [separate,test,if_true,ends,Option.any_some,List.all_eq_true,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at good
  rw [c.links_eq] at h
  obtain ⟨q,m,rfl,rfl⟩ := link_iff.mp h
  exact good q m

theorem test_has_target {p : Nat} (test : isTest a p) :
    ∃ l dst, fetch a p = some ⟨l,p,some dst⟩ ∧ tests l ∧ p+2 < dst ∧ dst < a.size := by
  simp only [isTest,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨l,x,dst⟩,read,h,k,hit,lo,hi⟩ := test
  change dst = some k at hit
  subst dst
  have atPC := read
  simp only [fetch,Array.find?_eq_some_iff_getElem] at atPC
  have e : x = p := by grind
  subst x
  exact ⟨l,k,read,h,lo,hi⟩

def Handled (d : Policy) (a b : Body) (ma mb da db : List Nat) (r : Links) (t : Point) :=
  (ma.contains t.x = false ∧ mb.contains t.y = false ∧
     (localOnly (kept a b ma mb) t.part ∨ preservesLog t.part) ∧
     (checkPoint d.mode d.args d.pool a b r t ∨ Jumps.Row a b r [] t.x t.y)) ∨
  (∃ q u v, t.part = .skip q u v ∧ checkCall d.args d.pool a b ma mb da db r t.x t.y u v q) ∨
  (∃ q i j k u v, t.part = .pick q i j k u v ∧ localOnly visible t.part ∧
     Choice.check d.args d.pool a b ma mb da db r t.x t.y i j k u v q) ∨
  (∃ c i j, t.part = .decision c i j ∧ localOnly visible t.part ∧
     Decision.check d.args d.pool a b ma mb da db r t.x t.y i j c) ∨
  (∃ q, t.part = .hoist q ∧ localOnly visible t.part ∧
     Hoist.check d.args d.pool a b ma mb da db r t.x t.y q) ∨
  Decision.Joint.parallel a b ma mb r t.x t.y

def Advances (a : Body) (mask owed : List Nat) (x : Nat) (next : Nat → Bool) : Prop :=
  ∃ op dst, mask.contains x ∧ owed.contains x ∧ fetch a x = some op ∧
    forward a x op = some dst ∧ next dst

theorem advances {x : Nat} {next : Nat → Bool}
    (ok : forwardRow a ma mb x next) : Advances a ma mb x next := by
  simp only [forwardRow,Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨mark,owed⟩,k,⟨op,read,jump⟩,link⟩ := ok
  exact ⟨op,k,mark,owed,read,jump,link⟩

theorem Checked.point {x y : Nat} (c : Checked d a b w ma mb) (h : links w x y) :
    ∃ t ∈ w, t.x = x ∧ t.y = y ∧
      (Handled d a b ma mb (due a true w ma) (due b false w mb) (links w) t ∨
       (Jumps.enabled d.args ∧
        (Advances a ma (due a true w ma) t.x (fun k => links w k t.y) ∨
         Advances b mb (due b false w mb) t.y (links w t.x)))) := by
  rw [c.links_eq] at h ⊢
  obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp h
  refine ⟨t,mem,rfl,rfl,?_⟩
  have ok := (c.facts.2.2.2 t mem).2
  unfold row at ok
  split at ok
  · left; right
    split at ok
    · exact .inl ⟨_,_,_,by assumption,ok⟩
    · obtain ⟨safe,checked⟩ := Bool.and_eq_true_iff.mp ok
      exact .inr (.inl ⟨_,_,_,_,_,_,by assumption,safe,checked⟩)
    · obtain ⟨safe,checked⟩ := Bool.and_eq_true_iff.mp ok
      exact .inr (.inr (.inl ⟨_,_,_,by assumption,safe,checked⟩))
    · obtain ⟨safe,checked⟩ := Bool.and_eq_true_iff.mp ok
      exact .inr (.inr (.inr (.inl ⟨_,by assumption,safe,checked⟩)))
    · contradiction
  · rcases Bool.or_eq_true_iff.mp ok with path | jump
    · rcases Bool.or_eq_true_iff.mp path with ok | paired
      · simp only [ordinary,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true] at ok
        exact .inl (.inl ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2.imp_right fun h => row_ok h.2⟩)
      · exact .inl (.inr (.inr (.inr (.inr (.inr (Bool.and_eq_true_iff.mp paired).2)))))
    · unfold redirect at jump
      split at jump
      · simp only [Bool.and_eq_true,Bool.or_eq_true] at jump
        exact .inr ⟨jump.1,jump.2.imp (fun j => advances j.2) (fun j => advances j.2)⟩
      · contradiction

end Site.Exec.Elision
