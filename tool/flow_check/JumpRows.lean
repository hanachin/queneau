import JumpGraph

/-! Every reachable pair is a checked interval, a common step, a
    common transfer without fallthrough, or a forward step on the right. -/
namespace Site.Exec.Jumps
open Flow

variable {d : Policy} {a b : Body} {w : Plan} {extra : List Nat} {i j : Nat}

structure Checked (d : Policy) (a b : Body) (w : Plan) (extra : List Nat) : Prop where
  checked : checkWith d a b ⟨w,extra⟩

theorem Checked.basic (c : Checked d a b w extra) : frameCheck a b w ∧ protectedPCs a b w := by
  have h := c.checked
  simp only [checkWith,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2,h.1.1.1.1.2⟩

theorem Checked.links_eq (c : Checked d a b w extra) : links w = link w := by
  have h := (inputs c.basic.1).1
  cases w with
  | nil => simp [link] at h
  | cons => rfl

theorem Checked.frames (c : Checked d a b w extra) : FrameMap a b w := by
  have h := inputs c.basic.1
  constructor
  · rw [c.links_eq]; exact h.1
  · rw [c.links_eq]; exact h.2
  · rw [c.links_eq]; exact Exec.closed c.basic.2
  · exact same_signature c.basic.1

theorem forward_ok {op : Op} {dst : Nat} (h : forward b j op = some dst) :
    op.pc = j ∧ op.label = plain "jump" ∧ op.dest = some dst ∧ j < dst ∧ dst ≤ b.size := by
  cases hx : op.dest <;> simp [forward,hx,guard] at h
  split at h
  · split at h <;> first | contradiction | simp_all
  · contradiction

theorem Checked.extras (c : Checked d a b w extra) (mem : extra.contains j) :
    ∃ op dst, fetch b j = some op ∧ forward b j op = some dst := by
  have h := c.checked
  simp only [checkWith,Bool.and_eq_true,List.all_eq_true] at h
  have ok := (h.1.2 j (by simpa using mem)).2
  obtain ⟨dst,e⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨op,hx,hf⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨op,dst,hx,hf⟩

inductive Row (a b : Body) (r : Links) (extra : List Nat) (i j : Nat) : Prop where
  | absent : extra.contains j = false → fetch a i = none → fetch b j = none →
      Row a b r extra i j
  | common {x y} : extra.contains j = false →
      fetch a i = some x → fetch b j = some y → x.label = y.label →
      targets r x.dest y.dest → r (nextPC x) (nextPC y) → Row a b r extra i j
  | transfer {x y} : extra.contains j = false →
      fetch a i = some x → fetch b j = some y → x.label = y.label →
      targets r x.dest y.dest → terminal x.label → (x.label.opcode != "jump" || x.dest.isSome) →
      Rows r (active a (nextPC x)) (active b (nextPC y)) → Row a b r extra i j
  | skip {y dst} : extra.contains j →
      fetch b j = some y → forward b j y = some dst → r i dst → Row a b r extra i j

theorem row_ok {t : Point} {r : Links} (ok : row a b extra r t) : Row a b r extra t.x t.y := by
  unfold row at ok
  split at ok
  · rename_i ha hb
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact .absent ok.1.1 ha hb
  · rename_i x y ha hb
    split at ok
    · rename_i yes
      simp only [Bool.and_eq_true] at ok
      have dst := ok.2
      cases e : forward b t.y y with
      | none => simp [e] at dst
      | some z => exact .skip yes hb e (by simpa [e] using dst)
    · rename_i no
      have off := Bool.eq_false_iff.mpr no
      simp only [matchOps,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok.2 with fall | ⟨⟨last,dest⟩,handlers⟩
      · exact .common off ha hb ok.1.1.2 ok.1.2 fall
      · exact .transfer off ha hb ok.1.1.2 ok.1.2 last (by simpa only [Bool.or_eq_true] using dest) (rows_ok handlers)
  · contradiction

theorem Checked.point (c : Checked d a b w extra) (here : links w i j) :
    (∃ t ∈ w, t.x = i ∧ t.y = j ∧ extra.contains j = false ∧ localOnly retained t.part ∧
      checkPoint d.mode d.args d.pool a b (links w) t) ∨
    Row a b (links w) extra i j := by
  rw [c.links_eq] at here ⊢
  obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp here
  have h := c.checked
  simp only [checkWith,Bool.and_eq_true,List.all_eq_true] at h
  have ok := h.2 t mem
  unfold validRow at ok
  split at ok
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact .inl ⟨t,mem,rfl,rfl,ok.1.1.2,ok.1.2,ok.2⟩
  right
  exact row_ok ok

private theorem filterBoth (allow keep : Label → Bool) (d : Decision.Cut) :
    d.labelsOK (fun l => allow l && keep l) ↔ d.labelsOK allow ∧ d.labelsOK keep := by
  have ok (c : Decision.Cell) : c.action.localOnly (fun l => allow l && keep l) =
      (c.action.localOnly allow && c.action.localOnly keep) := by
    cases c.action <;> rfl
  simp only [Decision.Cut.labelsOK,Bool.and_eq_true,List.all_eq_true,ok]
  grind

theorem both {allow keep : Label → Bool} {part : Part}
    (left : localOnly allow part) (right : localOnly keep part) :
    localOnly (fun l => allow l && keep l) part := by
  cases part <;>
    simp only [localOnly,filterBoth,Region.permitted,Replay.permits,Replay.Chain.permits,Skip.permits,
      Skip.letsThrough,SameValue.permit,Pred.permits,Pred.localOps,List.all_eq_true,
      Bool.and_eq_true] at left right ⊢
  all_goals grind

end Site.Exec.Jumps
