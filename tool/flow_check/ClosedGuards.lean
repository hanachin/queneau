import ScopedCall

/-! A local test *after* a retained block call can establish the needed
    fact about the result. Nothing about the return, yield count, or the
    suspended operands is assumed. The standard graph builder remains
    in force everywhere except this one checked pair of caller records. -/
namespace Flow.ClosedGuards
open Machine GuardFlow Scoped
open GuardIBF (depth work)

def Retained (a b : IBF.Raw) (i : Nat) (x y : IBF.Body)
    (g h : Graph) (pc : Nat) (op : Label) (c : Call) (child : Nat) (body : IBF.Body) : Prop :=
  a.records[i]? = some x ∧ b.records[i]? = some y ∧ x ≠ y ∧ a.records.set i y = b.records ∧
  x.frame.metadata[0]? = some 1 ∧ Images.supported x = true ∧ Images.supported y = true ∧
  GuardIBF.frames x.frame y.frame = true ∧
  g.filter (fun r => r.2.label.opcode == "send") = [(pc,⟨op,[pc+3]⟩)] ∧
  h.filter (fun r => r.2.label.opcode == "send") = [(pc,⟨op,[pc+3]⟩)] ∧
  g.lookup pc = some ⟨op,[pc+3]⟩ ∧ h.lookup pc = some ⟨op,[pc+3]⟩ ∧
  Call.read a.literals op = some c ∧ c.block? = some child ∧ 0 < c.argc ∧
  Call.Child a b i child body

instance (a b i x y g h pc op c child body) : Decidable (Retained a b i x y g h pc op c child body) := by
  unfold Retained
  infer_instance

def Checked (a b : IBF.Raw) : Prop :=
  ∃ i x y g h pc op c child body,
    Linear.blockGraph x = some g ∧ Linear.blockGraph y = some h ∧
    Retained a b i x y g h pc op c child body ∧
    GuardIBF.Agreement false a.literals x y

def check (a b : IBF.Raw) : Option (PLift (Checked a b)) := do
  let i := (a.records.zip b.records).findIdx (fun (u,v) => decide (u ≠ v))
  let x ← a.records[i]?
  let y ← b.records[i]?
  match hg : Linear.blockGraph x, hh : Linear.blockGraph y with
  | some g, some h =>
    let [(pc,node)] := g.filter (fun r => r.2.label.opcode == "send") | none
    let c ← Call.read a.literals node.label
    let child ← c.block?
    let body ← a.records[child]?
    if ok : Retained a b i x y g h pc node.label c child body ∧ wellFormed g ∧ wellFormed h then
      let ⟨_,result⟩ ← GuardFlow.inspect false a.literals g h depth work {} 0 0 none
      return ⟨by
        have held := ok.1
        have vg := ok.2.1
        have vh := ok.2.2
        obtain ⟨_,_,_,_,_,sx,sy,frame,_⟩ := held
        obtain ⟨xs,px,lg⟩ := Linear.block_program hg (shape.mp vg)
        obtain ⟨ys,py,lh⟩ := Linear.block_program hh (shape.mp vh)
        refine ⟨i,x,y,g,h,pc,node.label,c,child,body,hg,hh,ok.1,
          .inr ⟨frame,sx,sy,xs,ys,px,py,?_⟩⟩
        intro H rt alloc s n enough
        rw [Linear.simulation lg, Linear.simulation lh]
        exact result rt alloc s (Facts.empty s) n n enough enough⟩
    none
  | _, _ => none

def Outcome (a b : IBF.Raw) (n : Nat) : Prop :=
  (n = 0 → a.records = b.records) ∧ a.records.length = b.records.length ∧
  (∀ i : Nat, Option.Rel (GuardIBF.Agreement false a.literals) a.records[i]? b.records[i]?) ∧
  (GuardIBF.rows false a.literals a.records b.records 0 = some n ∨ n = 1 ∧ Checked a b)

theorem covered {a b} (ok : Checked a b) : Outcome a b 1 := by
  refine ⟨by simp,?_,?_,.inr ⟨rfl,ok⟩⟩
  · obtain ⟨i,_,y,_,_,_,_,_,_,_,_,_,⟨_,_,_,other,_⟩,_⟩ := ok
    rw [← other,List.length_set]
  · obtain ⟨i,x,y,_,_,_,_,_,_,_,_,_,⟨left,right,_,other,_⟩,proof⟩ := ok
    intro j
    by_cases eq : i = j
    · subst j
      rw [left,right]
      exact .some proof
    rw [←other,List.getElem?_set_ne eq]
    cases a.records[j]? with
    | none => exact .none
    | some v => exact .some (.inl rfl)

def compare (a b : IBF.Raw) : Option {n // Outcome a b n} := do
  match ok : GuardIBF.rows false a.literals a.records b.records 0 with
  | some n =>
    return ⟨n,by
      obtain ⟨_,zero,len,all⟩ := GuardIBF.rows_sound ok
      exact ⟨zero,len,all,.inl ok⟩⟩
  | none =>
    let extra ← check a b
    return ⟨1,covered extra.down⟩

def verify (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.decode left
  let b ← IBF.decode right
  if a.literals = b.literals then return (compare a b).map Subtype.val
  return none

theorem binary {left right n} (ok : verify left right = .ok (some n)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ Outcome a b n := by
  cases x : IBF.decode left <;> cases y : IBF.decode right <;>
    simp [verify,x,y,bind,Except.bind,pure,Except.pure] at ok
  rename_i a b
  split at ok
  · obtain ⟨hit,_,rfl⟩ := Option.map_eq_some_iff.mp (Except.ok.inj ok)
    exact ⟨a,b,rfl,rfl,by assumption,hit.property⟩
  · simp at ok

-- Same observation as the original guard checker. In particular the
-- continuation after a retained send receives no type premise.
theorem effects_of_agreement {p x y} (ok : GuardIBF.Agreement false p x y) (diff : x ≠ y) :
    ∃ xs ys, Linear.Program x xs ∧ Linear.Program y ys ∧
      ∀ {H : Type} (rt : Runtime H), Facts.Environment false p rt → ∀ (s : State H) n,
        2*depth < n →
        effects (Linear.execute xs (step p rt) n (some 0) s) =
        effects (Linear.execute ys (step p rt) n (some 0) s) := by
  obtain ⟨_,_,_,xs,ys,px,py,traces⟩ := ok.resolve_left diff
  refine ⟨xs,ys,px,py,?_⟩
  intro H rt alloc s n enough
  simpa only [effects_project] using congrArg effects (traces rt alloc s n enough)

theorem binary_effects {left right n} (ok : verify left right = .ok (some n)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧
      ∀ (i : Nat) (x y : IBF.Body), a.records[i]? = some x → b.records[i]? = some y → x ≠ y →
        ∃ xs ys, Linear.Program x xs ∧ Linear.Program y ys ∧
          ∀ {H : Type} (rt : Runtime H), Facts.Environment false a.literals rt → ∀ (s : State H) fuel,
            2*depth < fuel →
            effects (Linear.execute xs (step a.literals rt) fuel (some 0) s) =
            effects (Linear.execute ys (step b.literals rt) fuel (some 0) s) := by
  obtain ⟨a,b,hl,hr,pool,_,len,all,_⟩ := binary ok
  refine ⟨a,b,hl,hr,pool,len,?_⟩
  intro i x y hx hy diff
  have agree := all i
  rw [hx,hy] at agree
  cases agree with
  | some h =>
    rw [← pool]
    exact effects_of_agreement h diff

end Flow.ClosedGuards
