import SiteOffsets

/-! Two programs can refer to different sets of literal strings, even
    though a particular use elsewhere must still denote the very same
    object. Joint keys are only hints. Recheck each original graph,
    including shape, encoding, flags and sharing, after relocation. -/
namespace Site.Catalog

def branchName := "unobserved-branch-polls"
def forwardName := "unobserved-forward-jumps"
def interpolation (args : List String) := args.contains "literal-interpolation"
def enabled (args : List String) := interpolation args || args.contains forwardName || args.contains branchName

structure Layout where
  extra : Pool
  keys : Pool

def scalar (v : IBF.Literal) : Bool :=
  [241,242,243,245,68].contains v.tag ||
    ([69,84].contains v.tag && v.fields[0]?.getD 13 ≤ 12)

-- Existing slice certificates refer to the two consecutive slots
-- regardless of which endpoint occurs in the original program.
def extend (fixed keys : Pool) (v : IBF.Literal) : Pool :=
  if keys.contains v then keys else
    if (sliceStop fixed v).isSome then
      (keys.push (withStop v minusOne)).push (withStop v nilValue)
    else keys.push v

def plan (args : List String) (a b : IBF.Raw) : Layout := Id.run do
  let union := a.literals ++ b.literals
  let mut extra := if Offsets.enabled args then Offsets.extra args union else Exchange.extra args #[]
  let mut names := LiteralIndex.make (atoms ++ extra)
  for v in union do
    if scalar v && (LiteralIndex.find names v).isNone then
      names := LiteralIndex.add names v (atoms.size + extra.size)
      extra := extra.push v
  let fixed := atoms ++ extra
  let mut keys := #[]
  for x in [a,b] do
    for v in x.literals do
      if let some key := composite x.literals names v then keys := extend fixed keys key
  return ⟨extra,keys⟩

def project (layout : Layout) (x : IBF.Raw) : Option Image := do
  let (ids,q) ← slots x.literals layout.extra layout.keys
  guard (LiteralIndex.unique ids ∧ preserves x.literals q ids)
  buildImage x ids q

def Faithful (x : IBF.Raw) (v : Image) : Prop :=
  ∃ (ids : Array Nat) (q : Pool), buildImage x ids q = some v ∧ ids.toList.Nodup ∧
    ids.size = x.literals.size ∧
    ∀ (i : Nat) (obj : IBF.Literal), x.literals[i]? = some obj →
      ∃ (j : Nat) (obj' : IBF.Literal), ids[i]? = some j ∧ relocate ids obj = some obj' ∧ q[j]? = some obj'

theorem checked {layout : Layout} {x : IBF.Raw} {v : Image}
    (ok : project layout x = some v) : Faithful x v := by
  simp [project,guard,Option.bind_eq_some_iff,LiteralIndex.distinct] at ok
  obtain ⟨ids,q,_,⟨distinct,h⟩,image⟩ := ok
  have size := h
  simp only [preserves,Bool.and_eq_true,beq_iff_eq] at size
  exact ⟨ids,q,image,distinct,size.1,fun _ _ found => preserves_at h found⟩

-- Two occurrences with identical payloads may still denote different
-- objects. No successful relocation can merge their references.
theorem separates {layout : Layout} {x : IBF.Raw} {v : Image}
    (ok : project layout x = some v) :
    ∃ ids q, buildImage x ids q = some v ∧ ids.size = x.literals.size ∧
      (∀ i j, i < j → j < ids.size → ids[i]? ≠ ids[j]?) ∧
      ∀ (i : Nat) (obj : IBF.Literal), x.literals[i]? = some obj →
        ∃ j obj', ids[i]? = some j ∧ relocate ids obj = some obj' ∧ q[j]? = some obj' := by
  obtain ⟨ids,q,source,distinct,size,faithful⟩ := checked ok
  refine ⟨ids,q,source,size,?_,faithful⟩
  intro i j lt bound
  have hi := Nat.lt_trans lt bound
  have ne := List.pairwise_iff_getElem.mp distinct i j (by simpa using hi) (by simpa using bound) lt
  simpa [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem bound] using ne

end Site.Catalog
