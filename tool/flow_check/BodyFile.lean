import BodyContext

/-! Check every entry in both IBF images. An unchanged ISeq may own
    changed rescue or ensure handlers. Its entry still needs a row.
    Require one orderedRows row per index. The consumer cannot choose the
    indices, omit a failed analysis, or supply a different plan. -/
namespace Site.Exec.Stack.Context
open Flow Flow.Machine

variable {α β : Type}

private theorem orderedRows {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ n : Nat, xs[n]?.bind f = ys[n]? := by
  induction xs generalizing ys with
  | nil =>
    simp at ok
    subst ys
    simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,zs,tail,rfl⟩ := ok
    obtain ⟨size,here⟩ := ih tail
    refine ⟨by simp [size],?_⟩
    rintro (_|n)
    · exact h
    · exact here n

abbrev Rows (α : Type) := List (List (Claim α))

def Scheme.inventory (f : Scheme α) (args : List String) (a : Image) (maps : Maps) :
    Option (Rows α) :=
  (List.range a.bodies.size).mapM (f.gather args a maps)

theorem Scheme.indexed (f : Scheme α) {args : List String} {a : Image} {maps : Maps}
    {rows : Rows α} (ok : f.inventory args a maps = some rows) :
    rows.length = a.bodies.size ∧
    ∀ i, i < a.bodies.size → f.gather args a maps i = rows[i]? := by
  obtain ⟨size,here⟩ := orderedRows ok
  refine ⟨by simpa using size,?_⟩
  intro i bound
  simpa [List.getElem?_range bound] using here i

def Scheme.audit (f : Scheme α) (m : Nat) (args : List String) (left right : IBF.Input) :
    Except String (Option (Rows α)) := do
  let some a ← Site.readFor args left | return none
  let some b ← Site.readFor args right | return none
  if check m args a b then return f.inventory args a (plans m args a b)
  return none

variable {args : List String} {left right : IBF.Input} {m : Nat} {rows : Rows α}

private theorem decoded (f : Scheme α) (ok : f.audit m args left right = .ok (some rows)) :
    ∃ a b count, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      verify m args left right = .ok (some count) ∧ a.bodies.size = b.bodies.size ∧
      f.inventory args a (plans m args a b) = some rows := by
  cases hl : Site.readFor args left <;> simp [Scheme.audit,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i a
  cases a <;> simp at ok
  rename_i a
  cases hr : Site.readFor args right <;> simp [hr] at ok
  rename_i b
  cases b <;> simp at ok
  rename_i b
  by_cases pass : check m args a b
  · let n := ((a.bodies.zip b.bodies).filter (fun (l,r) => decide (l ≠ r))).size
    refine ⟨a,b,n,rfl,rfl,?_,?_,by simpa [pass] using ok⟩
    · simp [verify,hl,hr,bind,Except.bind,pure,Except.pure,pass,n]
    · simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
      exact pass.1.2.1
  · simp [pass] at ok

-- Each row is independently sufficient at *all* paired entries of its
-- body under one common host. A handler also occurs in the row of every
-- owner which can enter it. No global assumption on intermediate PCs.
theorem Scheme.file (f : Scheme α) (ok : f.audit m args left right = .ok (some rows)) :
    ∃ a b count, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      verify m args left right = .ok (some count) ∧
      rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
      ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
        ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Scope.Opaque a host → f.Holds args a host s cs →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,n,l,r,v,same,report⟩ := decoded f ok
  obtain ⟨a',b',l',r',proof⟩ := f.gathered v
  rw [l] at l'
  rw [r] at r'
  cases l'
  cases r'
  obtain ⟨size,cert⟩ := f.indexed report
  refine ⟨a,b,n,l,r,v,size,size.trans same,?_⟩
  intro i bound
  have row := List.getElem?_eq_getElem (l := rows) (i := i) (by omega)
  exact ⟨_,row,proof i _ ((cert i bound).trans row)⟩

end Site.Exec.Stack.Context
