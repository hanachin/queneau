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
    (∀ pc ∈ ma, isTest a pc) ∧ (∀ pc ∈ mb, isTest b pc) ∧
    ∀ t ∈ w, separate w t ∧ row d a b ma mb (link w) t := by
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
    ∃ dst, fetch a p = some ⟨plain "branchif",p,some dst⟩ ∧ p+2 < dst ∧ dst < a.size := by
  simp only [isTest,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨l,x,dst⟩,read,h,k,hit,lo,hi⟩ := test
  change l = _ at h
  change dst = some k at hit
  subst dst l
  have atPC := read
  simp only [fetch,Array.find?_eq_some_iff_getElem] at atPC
  refine ⟨k,?_,lo,hi⟩
  have e : x = p := by grind
  subst x
  exact read

theorem Checked.point {x y : Nat} (c : Checked d a b w ma mb) (h : links w x y) :
    ∃ t ∈ w, t.x = x ∧ t.y = y ∧
      ((ma.contains t.x = false ∧ mb.contains t.y = false ∧ localOnly visible t.part ∧
        checkPoint d.mode d.args d.pool a b (links w) t) ∨
       ∃ q u v, t.part = .skip q u v ∧ checkCall d.args d.pool a b ma mb (links w) t.x t.y u v q) := by
  rw [c.links_eq] at h ⊢
  obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp h
  refine ⟨t,mem,rfl,rfl,?_⟩
  have ok := (c.facts.2.2.2 t mem).2
  unfold row at ok
  split at ok
  · right
    split at ok
    · exact ⟨_,_,_,by assumption,ok⟩
    · contradiction
  · simp only [ordinary,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact .inl ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

end Site.Exec.Elision
