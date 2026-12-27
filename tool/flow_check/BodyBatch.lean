import BodyIBF

/-! Reuse the input to several contract checks. Neither the certificate nor
    the outcome of one mode is reused in another mode. -/
namespace Site.Exec.Batch

private def changed (a b : Image) (i : Fin a.bodies.size) : Bool :=
  decide (some a.bodies[i] ≠ b.bodies[i.val]?)

variable {a b : Image} {i : Fin a.bodies.size} (m : Nat) (args : List String)

private theorem skipped (same : changed a b i = false) :
    result m args a b i = some 0 := by
  simp [changed] at same
  simp [result, ← same, pair, bind, Option.bind,
    pure]

private def mask (n : Nat) (rows : List (Option Nat)) : Nat :=
  rows.foldl (fun acc r => acc ||| r.getD 0) n

-- Each omitted body contributes a successful check and zero bits.
private theorem prune (a b : Image) (xs : List (Fin a.bodies.size)) :
    let short := (xs.filter (changed a b)).map (result m args a b)
    let full := xs.map (result m args a b)
    short.all Option.isSome = full.all Option.isSome ∧ ∀ n, mask n short = mask n full := by
  induction xs with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨ok,bits⟩ := ih
    cases h : changed a b x
    · simp [h,skipped m args h,ok,mask,List.foldl_cons] at bits ⊢
      exact bits
    · simp [h,ok,mask,List.foldl_cons] at bits ⊢
      intro n
      apply bits

structure Job where
  left : Image
  right : Image
  eligible : Bool
  indices : List (Fin left.bodies.size)

private def job (a b : Image) : Job :=
  let eligible := decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies)
  ⟨a,b,eligible,if eligible then (List.finRange a.bodies.size).filter (changed a b) else []⟩

private def run (j : Job) : Bool :=
  j.eligible && (let rows := j.indices.map (result m args j.left j.right)
                 rows.all Option.isSome && familiesOK m j.left j.right rows)

private theorem run_eq (a b : Image) : run m args (job a b) = check m args a b := by
  obtain ⟨ok,bits⟩ := prune m args a b (List.finRange a.bodies.size)
  unfold mask at bits
  simp only [run,job,check,familiesOK]
  split <;> simp_all only [Bool.false_and]

private def prepare (x y : IBF.Input) : Except String (Option Job) := do
  let some (a,b) ← readPair args x y | return none
  return some (job a b)

private def answer (prepared : Except String (Option Job)) : Except String (Option Nat) := do
  let some j ← prepared | return none
  if run m args j then
    return some ((j.left.bodies.zip j.right.bodies).filter (fun (x,y) => decide (x ≠ y))).size
  return none

private theorem answer_eq (x y : IBF.Input) :
    answer m args (prepare args x y) = verify m args x y := by
  cases hl : readPair args x y <;>
    simp [answer,prepare,verify,hl,bind,Except.bind,pure,Except.pure]
  rename_i v
  cases v <;> simp
  rename_i pair
  obtain ⟨a,b⟩ := pair
  simp [run_eq]
  rfl

structure Saved where
  options : List String
  left : IBF.Input
  right : IBF.Input
  data : Except String (Option Job)
  valid : data = prepare options left right

private def reuse (previous : Option Saved) (x y : IBF.Input) : Saved :=
  match previous with
  | some s =>
    if s.options = args ∧ s.left.stamp = x.stamp ∧ s.right.stamp = y.stamp ∧
        s.left = x ∧ s.right = y then s
    else ⟨args,x,y,prepare args x y,rfl⟩
  | none => ⟨args,x,y,prepare args x y,rfl⟩

private theorem reuse_eq (previous : Option Saved) (x y : IBF.Input) :
    (reuse args previous x y).data = prepare args x y := by
  cases previous with
  | none => rfl
  | some s =>
    simp only [reuse]
    split
    · next eq => rw [s.valid,eq.1,eq.2.2.2.1,eq.2.2.2.2]
    · rfl

-- Reuse decoding and lossless relocation for an independent decision.
-- A miss or a decode error must be indistinguishable from a fresh read.
def inputs (previous : Option Saved) (x y : IBF.Input) :
    Except String (Option (Image × Image)) × Saved :=
  let s := reuse args previous x y
  (s.data.map (fun work => work.map (fun j => (j.left,j.right))),s)

theorem inputs_eq (previous : Option Saved) (x y : IBF.Input) :
    (inputs args previous x y).1 = readPair args x y := by
  simp only [inputs,reuse_eq]
  cases h : readPair args x y <;>
    simp [prepare,h,bind,Except.bind,pure,Except.pure,Except.map]
  rename_i v
  cases v <;> rfl

def dispatch (previous : Option Saved) (x y : IBF.Input) :
    Except String (Option Nat) × Saved :=
  let s := reuse args previous x y
  (answer m args s.data,s)

-- The previous request may have had any inputs, contracts and mode.
-- Exact bytes (not just size and stamp) are part of both keys.
theorem dispatch_eq (previous : Option Saved) (x y : IBF.Input) :
    (dispatch m args previous x y).1 = verify m args x y := by
  simp only [dispatch,reuse_eq,answer_eq]

end Site.Exec.Batch
