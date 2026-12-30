import ScopedPolls
import FrameNumbers

/-! A file-scoped numeric grant must survive the full-image check on
    both sides, even when a proposed plan uses additional search hints,
    jump relocation, poll projection or a move in another body. -/
namespace Site.FileNumber

open Flow
variable {args hints : List String} {p : Pool} {a b : Body} {l : Label} {r : Rule}

theorem keep {key : String} (more : args ⊆ hints)
    (ok : permit args p a l = some key) : permit hints p a l = some key := by
  simp [permit,guard,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨⟨entry,present,kind⟩,file,left,name,got,⟨mem,required⟩,parts,rfl⟩ := ok
  exact ⟨⟨entry,more present,kind⟩,file,left,name,got,⟨more mem,more required⟩,parts,rfl⟩

-- Proposal search may temporarily supply additional unqualified names.
-- Removing them can only remove grants, never introduce a different path.
theorem restrict (more : args ⊆ hints) (ok : aligned hints p a b r) :
    aligned args p a b r := by
  cases op : operand r with
  | none => simp [aligned,op]
  | some label =>
    cases granted : permit args p a label with
    | none => simp [aligned,op,granted]
    | some key =>
      simpa [aligned,op,granted,keep more granted] using ok

end Site.FileNumber

namespace Site.Exec
open Flow Flow.Machine Stack

section
variable {m : Nat} {args hints : List String} {p : Pool} {a b : Body} {t : Point}

theorem file_number_with_hints {r : Links} {first u v : Nat} {rule : Rule}
    (more : args ⊆ hints) (ok : checkPoint m hints p a b r t)
    (part : t.part = .law first rule u v) (permission : authorized args p a rule)
    (only : FileNumber.independent args p a rule = false) :
    ∃ l file name, FileNumber.Witness args p a b rule l file name := by
  simp only [checkPoint,checkUsing,part,Bool.and_eq_true] at ok
  exact FileNumber.checked permission (FileNumber.restrict more ok.1.1.1.1.2) only

end

namespace Stack.NumberAdmission

theorem search_subset (args : List String) (a b : Image) : args ⊆ search args a b := by
  intro x present
  unfold search
  split
  · simp only [Id.run_bind,Id.run_pure]
    exact List.mem_append_left _ present
  · exact present

end Stack.NumberAdmission

variable {m i first u v : Nat} {args hints : List String} {p : Pool} {x y : Body}
  {t : Point} {rule : Rule} {w : Plan} {a b : Image}

theorem Pair.point (pair : Pair m hints p x y w) (mem : t ∈ w) :
    ∃ r, checkPoint m hints p x y r t := by
  cases pair with
  | same => contradiction
  | changed verified =>
    have check := verified.checked
    simp only [validate,Bool.and_eq_true,List.all_eq_true] at check
    exact ⟨_,check.2 t mem⟩

theorem Frames.Mixed.Checked.law (ev : Frames.Mixed.Checked hints a b)
    (mem : t ∈ Frames.Mixed.maps hints a b i) (part : t.part = .law first rule u v) :
    ∃ r, checkPoint 4096 hints a.pool (atIndex a i) (atIndex b i) r t := by
  suffices ∀ {w xs}, Frames.Mixed.Witness hints a b i w xs → t ∈ w →
      ∃ r, checkPoint 4096 hints a.pool (atIndex a i) (atIndex b i) r t from
    this (ev.rows i) mem
  intro w xs row member
  cases row with
  | regular pair => exact pair.point member
  | moving =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    contradiction

theorem Jumps.Checked.law {extra : List Nat} {d : Jumps.Policy}
    (ev : Jumps.Checked d x y w extra) (mem : t ∈ w) (part : t.part = .law first rule u v) :
    ∃ r, checkPoint d.mode d.args d.pool x y r t := by
  have check := ev.checked
  simp only [Jumps.checkWith,Bool.and_eq_true,List.all_eq_true] at check
  have here := check.2 t mem
  simp only [Jumps.validRow,Jumps.stopsAt,part,Option.isSome_some,if_true,Bool.and_eq_true] at here
  exact ⟨_,here.2⟩

theorem Elision.Matched.law {f : Maps} {ma mb : Jumps.Masks}
    (ev : Elision.Matched m hints a b f ma mb)
    (mem : t ∈ f i) (part : t.part = .law first rule u v) :
    ∃ r, checkPoint m hints a.pool (atIndex a i) (atIndex b i) r t := by
  rcases ev.bodies i with ⟨_,⟨_,pair⟩|jump⟩|branch
  · exact pair.point mem
  · exact jump.law mem part
  · have here := (branch.facts.2.2.2 t mem).2
    simp [Elision.row,part,Elision.fork,Elision.redirect,Elision.ordinary] at here
    exact ⟨_,here.2⟩

-- A site which has no ordinary, unscoped justification either spends a
-- real grant from this file or has separate instruction evidence. No
-- name discovered during search appears in either conclusion.
def FileOrEvidence (args : List String) (a b : Image) (i : Nat) (t : Point) (rule : Rule) :=
  (∃ l file name, FileNumber.Witness args a.pool (atIndex a i) (atIndex b i) rule l file name) ∨
    (NumberAdmission.ordinary args a i t = false ∧ ∃ q,
      NumberEvidence.identify args a b i t = some q ∧ NumberEvidence.Valid args a b i t q)

-- The unextended policy also covers jump, projected branch and
-- multiple-assignment plans. There is no hint or inferred alternative.
theorem file_number_direct
    (route :
      (Jumps.accept m args a b ∧ t ∈ Jumps.maps m args a b i) ∨
      (Elision.accept m args a b ∧ t ∈ Elision.maps m args a b i) ∨
      (m = 4096 ∧ Frames.Mixed.accept args a b ∧ t ∈ Frames.Mixed.maps args a b i))
    (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    a.pool = b.pool ∧ ∃ l file name,
      FileNumber.Witness args a.pool (atIndex a i) (atIndex b i) rule l file name := by
  suffices a.pool = b.pool ∧ ∃ r, checkPoint m args a.pool (atIndex a i) (atIndex b i) r t by
    obtain ⟨pool,r,point⟩ := this
    exact ⟨pool,file_number_at point part only⟩
  rcases route with ⟨ok,mem⟩|⟨ok,mem⟩|⟨rfl,ok,mem⟩
  · have ev := (Jumps.accepted ok).2.1
    refine ⟨ev.pool,?_⟩
    rcases ev.bodies i with ⟨_,pair⟩|jump
    · exact pair.point mem
    · exact jump.law mem part
  · have ev := (Elision.accepted ok).2.1
    exact ⟨ev.pool,ev.law mem part⟩
  · have ev := Frames.Mixed.checked ok
    exact ⟨ev.linked.pool,ev.law mem part⟩

private theorem fileOrEvidence (more : args ⊆ hints)
    (checked : ∃ r, checkPoint m hints a.pool (atIndex a i) (atIndex b i) r t)
    (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false)
    (other : NumberAdmission.ordinary args a i t = false → ∃ q,
      NumberEvidence.identify args a b i t = some q ∧ NumberEvidence.Valid args a b i t q) :
    FileOrEvidence args a b i t rule := by
  obtain ⟨r,ok⟩ := checked
  cases permission : NumberAdmission.ordinary args a i t with
  | false => exact .inr ⟨permission,other permission⟩
  | true =>
    simp only [NumberAdmission.ordinary,part] at permission
    exact .inl (file_number_with_hints more ok part permission only)

theorem Stack.NumberAdmission.file_number (ok : NumberAdmission.accept m args a b)
    (mem : t ∈ plans m (NumberAdmission.search args a b) a b i)
    (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    FileOrEvidence args a b i t rule :=
  fileOrEvidence (NumberAdmission.search_subset args a b)
    (((NumberAdmission.linked ok).bodies i).point mem) part only (NumberAdmission.required ok mem)

theorem Stack.ScopedPolls.file_number (ok : ScopedPolls.accept args a b)
    (mem : t ∈ ScopedPolls.plans args a b i) (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    FileOrEvidence args a b i t rule := by
  have ev := ScopedPolls.checked ok
  exact fileOrEvidence (NumberAdmission.search_subset args a b)
    ((Elision.accepted ev.linked).2.1.law mem part) part only (ev.justified mem)

theorem Frames.Mixed.Numbers.file_number (ok : Frames.Mixed.Numbers.accept args a b)
    (mem : t ∈ Frames.Mixed.maps (NumberAdmission.search args a b) a b i)
    (part : t.part = .law first rule u v)
    (only : FileNumber.independent args a.pool (atIndex a i) rule = false) :
    FileOrEvidence args a b i t rule := by
  have ev := Frames.Mixed.Numbers.checked ok
  exact fileOrEvidence (NumberAdmission.search_subset args a b)
    (ev.frame.law mem part) part only (Frames.Mixed.Numbers.receipt ev mem)

end Site.Exec
