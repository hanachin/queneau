import ScopedCall

/-! A local test *after* a retained block call can establish the needed
    fact about the result. Nothing about the return, yield count, or the
    suspended operands is assumed. The standard graph builder remains
    in force everywhere except individually checked pairs of caller records. -/
namespace Flow.ClosedGuards
open Machine GuardFlow Scoped
open GuardIBF (depth work)

def Retained (a b : IBF.Raw) (i : Nat) (x y : IBF.Body)
    (g h : Graph) (pc : Nat) (op : Label) (c : Call) (child : Nat) (body : IBF.Body) : Prop :=
  a.records[i]? = some x ∧ b.records[i]? = some y ∧ x ≠ y ∧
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

def Checked (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) : Prop :=
  ∃ g h pc op c child body,
    Linear.blockGraph x = some g ∧ Linear.blockGraph y = some h ∧
    Retained a b i x y g h pc op c child body ∧
    GuardIBF.Agreement false a.literals x y

def check (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) : Option (PLift (Checked a b i x y)) := do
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
        obtain ⟨_,_,_,_,sx,sy,frame,_⟩ := held
        obtain ⟨xs,px,lg⟩ := Linear.block_program hg (shape.mp vg)
        obtain ⟨ys,py,lh⟩ := Linear.block_program hh (shape.mp vh)
        refine ⟨g,h,pc,node.label,c,child,body,hg,hh,ok.1,
          .inr ⟨frame,sx,sy,xs,ys,px,py,?_⟩⟩
        intro H rt alloc s n enough
        rw [Linear.simulation lg, Linear.simulation lh]
        exact result rt alloc s (Facts.empty s) n n enough enough⟩
    none
  | _, _ => none

-- The file checker and the provider dialogue use exactly the same
-- local proof. No type provider may supply a claim for these records.
def Local (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) : Prop :=
  (Images.flow x y || GuardIBF.guarded a.literals x y) = true ∨ Checked a b i x y

def localProof (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) :
    Option (PLift (Local a b i x y)) := do
  if hit : (Images.flow x y || GuardIBF.guarded a.literals x y) = true then
    return ⟨.inl hit⟩
  let extra ← check a b i x y
  return ⟨.inr extra.down⟩

theorem Local.sound {a b i x y} (ok : Local a b i x y) :
    GuardIBF.Agreement false a.literals x y := by
  rcases ok with simple | ⟨_,_,_,_,_,_,_,_,_,_,agree⟩
  · exact GuardIBF.changed simple
  · exact agree

def rows (a b : IBF.Raw) : Nat → List IBF.Body → List IBF.Body → Option Nat
  | _, [], [] => some 0
  | start, x :: xs, y :: ys => do
    if x = y then rows a b (start+1) xs ys
    else
      let _ ← localProof a b start x y
      return (← rows a b (start+1) xs ys) + 1
  | _, _, _ => none

def Outcome (a b : IBF.Raw) (start : Nat) (xs ys : List IBF.Body) (n : Nat) :=
  (n = 0 → xs = ys) ∧ xs.length = ys.length ∧
  ∀ i : Nat, Option.Rel (fun x y => x = y ∨ Local a b (start+i) x y) xs[i]? ys[i]?

theorem rows_sound {a b start xs ys n} (ok : rows a b start xs ys = some n) :
    Outcome a b start xs ys n := by
  induction xs generalizing start ys n with
  | nil =>
    cases ys <;> simp [rows] at ok
    exact ⟨fun _ => rfl,rfl,fun _ => by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have pair : (x = y ∨ Local a b start x y) ∧
          ∃ m, rows a b (start+1) xs ys = some m ∧ (n = 0 → x = y ∧ m = 0) := by
        simp only [rows] at ok
        split at ok
        · exact ⟨.inl (by assumption),n,ok,fun h => ⟨by assumption,h⟩⟩
        · simp [Option.bind_eq_some_iff] at ok
          obtain ⟨⟨proof,_⟩,m,done,rfl⟩ := ok
          exact ⟨.inr proof.down,m,done,by simp⟩
      obtain ⟨head,m,next,zero⟩ := pair
      obtain ⟨z,len,all⟩ := ih next
      refine ⟨fun h => by rw [(zero h).1,z (zero h).2],by simp [len],?_⟩
      intro i
      cases i with
      | zero => exact .some head
      | succ i =>
        simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using all i

def verify (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.decode left
  let b ← IBF.decode right
  if a.literals = b.literals then return rows a b 0 a.records b.records
  return none

theorem binary {left right n} (ok : verify left right = .ok (some n)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ Outcome a b 0 a.records b.records n := by
  cases x : IBF.decode left <;> cases y : IBF.decode right <;>
    simp [verify,x,y,bind,Except.bind,pure,Except.pure] at ok
  rename_i a b
  split at ok
  · exact ⟨a,b,rfl,rfl,by assumption,rows_sound (Except.ok.inj ok)⟩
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
  obtain ⟨a,b,hl,hr,pool,_,len,all⟩ := binary ok
  refine ⟨a,b,hl,hr,pool,len,?_⟩
  intro i x y hx hy diff
  have agree := all i
  rw [hx,hy] at agree
  cases agree with
  | some h =>
    rw [← pool]
    exact effects_of_agreement (h.resolve_left diff).sound diff

end Flow.ClosedGuards
