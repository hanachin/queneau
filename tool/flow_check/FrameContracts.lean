import FrameTrace
import Composed

/-! A single frame engine executes both structural moves and contracts.
    A contract is checked at each reachable entry, against the current
    activation. It cannot cover a shared instruction or a retained leave.
    No per-visit premise applies to a shift, return or shared operation. -/
namespace Site.Exec.Frames.Mixed
open Flow Flow.Machine Stack

variable {H : Type} {args : List String} {a b : Image} {u : Engine H} {maps : Maps}
  {i j k : Nat} {l r : List (Saved H)} {s : State H} {log : History}

def eligible (w : Plan) (t : Point) : Bool :=
  match t.part with
  | .same | .endPC | .terminal _ => true
  | .law _ rule x y =>
    decide (sharedPrefix (core rule) = 0) &&
    Trace.plainPath (core rule).old.toList && Trace.plainPath (core rule).new.toList &&
    w.all fun z => decide (z.x ≤ t.x ∧ z.y ≤ t.y ∨ x ≤ z.x ∧ y ≤ z.y)
  | _ => false

-- Strict ordering and the half-open bound in eligible exclude BOTH
-- ends of an unrelated point from every hidden contract interval.
theorem visible {w : Plan} (order : Composed.orderedFrom 0 0 w)
    (ok : w.all (eligible w)) {z : Point} (mem : z ∈ w) (keep : needsContract z.part = false) :
    w.any (Trace.interior true z.x) = false ∧ w.any (Trace.interior false z.y) = false := by
  have out (t : Point) (h : t ∈ w) :
      Trace.interior true z.x t = false ∧ Trace.interior false z.y t = false := by
    have row := List.all_eq_true.mp ok t h
    cases kind : t.part <;> simp [Trace.interior,kind]
    rename_i first rule x y
    simp only [eligible,kind,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at row
    have neq : z ≠ t := by
      rintro rfl
      simp [kind,needsContract] at keep
    have different : ¬(z.x = t.x ∨ z.y = t.y) := fun e => neq (Composed.unique order mem h e)
    have apart := row.2 z mem
    omega
  simp only [List.any_eq_false]
  exact ⟨fun t h => by simp [(out t h).1],fun t h => by simp [(out t h).2]⟩

def Inputs (args : List String) (a : Image) (maps : Maps) (u : Engine H) (initial : Run H) :=
  ∀ n i rest pc s log,
    (walk (Frames.advance a u) n initial).1 = ⟨i,rest,⟨.pc pc s,log⟩⟩ →
    ∀ t ∈ obligations maps i, t.x = pc →
      Need args a.pool (reading (u.parent i) (u.host.vm i)) s log t.part ∧
      localOnly (Trace.inlineAt u a.pool i) t.part

private theorem law (conn : Connections a b maps) (pending : Pending maps l r)
    (visits : Journal H) {t : Point} (mem : t ∈ maps i)
    {first x y : Nat} {rule : Rule} (kind : t.part = .law first rule x y)
    (ok : eligible (maps i) t)
    (here : Exec.checkPoint 4096 args a.pool (atIndex a i) (atIndex b i) (links (maps i)) t)
    (need : Need args a.pool (reading (u.parent i) (u.host.vm i)) s log t.part)
    (pass : localOnly (Trace.inlineAt u a.pool i) t.part) :
    Trace.Progress a b u maps (embed i l visits ⟨.pc t.x s,log⟩)
      (embed i r visits ⟨.pc t.y s,log⟩) := by
  simp only [eligible,kind,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [Exec.checkPoint,Exec.checkUsing,kind,Bool.and_eq_true] at here
  have dst := here.1.2
  have paths := here.2
  simp only [Join.check,ok.1.1.1,Bool.and_eq_true,decide_eq_true_eq] at paths
  simp only [kind,Need,localOnly,Bool.and_eq_true] at need pass
  obtain ⟨n,hn,left⟩ := Trace.follow (a := a) (left := Trace.mask maps true)
    paths.1.2 (fun pc lo hi => List.any_eq_true.mpr ⟨t,mem,by simp [Trace.interior,kind,lo,hi]⟩)
    ok.1.1.2 pass.1 l visits s log
  have rightPass := pass.2
  rw [conn.pool] at rightPass
  obtain ⟨m,hm,right⟩ := Trace.follow (a := b) (left := Trace.mask maps false)
    paths.2 (fun pc lo hi => List.any_eq_true.mpr ⟨t,mem,by simp [Trace.interior,kind,lo,hi]⟩)
    ok.1.2 rightPass r visits s log
  refine ⟨n,m,hn paths.1.1.1,hm paths.1.1.2,?_⟩
  rw [left,right,← conn.pool]
  have eq := Exec.local_sound need
  unfold Site.run at eq
  rw [← Array.foldl_toList,← Array.foldl_toList] at eq
  unfold along
  rw [eq]
  cases List.foldl (fun v op => scalar a.pool (reading (u.parent i) (u.host.vm i)) op v)
      (Batch.live s log) (core rule).new.toList with
  | live => exact ⟨⟨pending,.pc dst⟩,rfl⟩
  | stop => exact ⟨⟨pending,.finish ((conn.bodies i).closed _ _ dst) _ _⟩,rfl⟩

private theorem extract {x y : Body} {w : Plan} {p : Pool}
    (row : Pair 4096 args p x y w) (pc : links w j k) :
    w = [] ∨ ∃ t ∈ w, t.x = j ∧ t.y = k ∧ Exec.checkPoint 4096 args p x y (links w) t := by
  cases row with
  | same => exact .inl rfl
  | changed v =>
    rw [v.links_eq] at pc ⊢
    obtain ⟨t,mem,rfl,rfl⟩ := link_iff.mp pc
    have ok := v.checked
    simp only [Exec.validate,Bool.and_eq_true,List.all_eq_true] at ok
    exact .inr ⟨t,mem,rfl,rfl,ok.2 t mem⟩

theorem regular (conn : Connections a b maps) (pending : Pending maps l r)
    (visits : Journal H) (row : Pair 4096 args a.pool (atIndex a i) (atIndex b i) (maps i))
    (order : Composed.orderedFrom 0 0 (maps i)) (ok : (maps i).all (eligible (maps i)))
    (pc : links (maps i) j k)
    (input : ∀ t ∈ obligations maps i, t.x = j →
      Need args a.pool (reading (u.parent i) (u.host.vm i)) s log t.part ∧
      localOnly (Trace.inlineAt u a.pool i) t.part) :
    Trace.Progress a b u maps (embed i l visits ⟨.pc j s,log⟩)
      (embed i r visits ⟨.pc k s,log⟩) := by
  rcases extract row pc with blank | ⟨t,mem,rfl,rfl,here⟩
  · exact Trace.transit conn pending visits (by simp [Trace.mask,blank])
      (row.transit pc (by simp [blank]))
  have valid := List.all_eq_true.mp ok t mem
  by_cases required : needsContract t.part
  · obtain ⟨need,pass⟩ := input t (List.mem_filter.mpr ⟨mem,required⟩) rfl
    have shape := valid
    cases kind : t.part <;> simp [kind,needsContract,eligible] at required shape
    exact law conn pending visits mem kind valid here need pass
  · refine Trace.transit conn pending visits (visible order ok mem (by simpa using required))
      (Exec.point (conn.bodies i).closed here ?_ ?_)
    all_goals cases kind : t.part <;> simp [kind,needsContract,Need,localOnly] at required ⊢
    rfl

end Site.Exec.Frames.Mixed
