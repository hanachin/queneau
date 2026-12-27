import JumpSimulation
import BodyBatch

/-! A single selection per ISeq. In a file with other requested
    contracts we first try the existing verified plan for each body.
    The forward-jump path is available only by explicit opt-in. -/
namespace Site.Exec.Jumps
open Flow Flow.Machine Stack

structure Pick (m : Nat) (args : List String) (a b : Image) (i : Nat) extends Chart where
  used : Nat
  blocks : Blocks.check a b i plan
  sound : (extra = [] ∧ Pair m args a.pool (atIndex a i) (atIndex b i) plan) ∨
    Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) plan extra

private def unchanged {m : Nat} {args : List String} {a b : Image} {i : Nat}
    (h : atIndex a i = atIndex b i) : Pick m args a b i :=
  ⟨⟨[],[]⟩,0,by simp [Blocks.check],.inl ⟨rfl,by rw [h]; exact .same⟩⟩

private def existing (m : Nat) (args : List String) (a b : Image) (i : Nat) :
    Option (Pick m args a b i) := do
  guard (m == 4096)
  if lt : i < a.bodies.size then
    let u : Fin a.bodies.size := ⟨i,lt⟩
    match eq : Exec.result m args a b u with
    | none => none
    | some bits =>
      have ev := (Exec.row (show (Exec.result m args a b u).isSome from by rw [eq]; rfl)).2
      let plan := selected m args a.pool (atIndex a i) (atIndex b i)
      have verified : Blocks.check a b i plan ∧
          Pair m args a.pool (atIndex a i) (atIndex b i) plan := by
        obtain ⟨x,y,hx,hy,blocks,ok⟩ := ev
        change a.bodies[i]? = some x at hx
        change b.bodies[i]? = some y at hy
        simp only [atIndex,plan,hx,hy,Option.getD_some]
        refine ⟨blocks,?_⟩
        rcases ok with rfl | good
        · simp only [selected,if_true]; exact .same
        · exact .changed good
      return ⟨⟨plan,[]⟩,bits,verified.1,.inl ⟨rfl,verified.2⟩⟩
  else none

def choose (m : Nat) (args : List String) (a b : Image) (i : Nat) :
    Option (Pick m args a b i) := do
  if same : atIndex a i = atIndex b i then return unchanged same
  if let some ordinary := existing m args a b i then return ordinary
  let d : Policy := ⟨m,args,a.pool⟩
  let g ← if m == 4096 then
      (discover (atIndex a i) (atIndex b i)).orElse fun _ =>
        proposeWith d (atIndex a i) (atIndex b i)
    else proposeWith d (atIndex a i) (atIndex b i)
  if ok : checkWith d (atIndex a i) (atIndex b i) g ∧ Blocks.check a b i g.plan then
    return ⟨g,g.used,ok.2,.inr ⟨ok.1⟩⟩
  else none

def chart (m : Nat) (args : List String) (a b : Image) (i : Nat) : Chart :=
  ((choose m args a b i).map Pick.toChart).getD ⟨[],[]⟩

def maps (m : Nat) (args : List String) (a b : Image) : Maps :=
  fun i => (chart m args a b i).plan

def mask (m : Nat) (args : List String) (a b : Image) : Masks :=
  fun i => (chart m args a b i).extra

private def flowOK (m : Nat) (args : List String) (a b : Image) :=
  (m == mode || m == 4096) && enabled args &&
    decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies) &&
    (let rows := (List.range a.bodies.size).map fun i => (choose m args a b i).map (·.used)
     rows.all Option.isSome && rows.any (fun bits => bits.any (fun n => n &&& mode != 0)) && familiesOK m a b rows)

def accept (m : Nat) (args : List String) (a b : Image) :=
  flowOK m args a b && Reassignment.screen args a b

variable {m : Nat} {args : List String} {a b : Image}

theorem captures (ok : accept m args a b) : Reassignment.screen args a b :=
  (Bool.and_eq_true_iff.mp ok).2

theorem accepted (ok : accept m args a b) :
    enabled args ∧ Matched m args a b (maps m args a b) (mask m args a b) ∧
    ∀ i, Blocks.check a b i (maps m args a b i) := by
  have ok := (Bool.and_eq_true_iff.mp ok).1
  simp only [flowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,
    Function.comp_apply,Option.isSome_map] at ok
  have size := ok.1.2.2.1
  have each (i : Nat) : ∃ c, choose m args a b i = some c := by
    by_cases lt : i < a.bodies.size
    · exact Option.isSome_iff_exists.mp (ok.2.1.1 i (List.mem_range.mpr lt))
    have eq : atIndex a i = atIndex b i := by
      have hi : b.bodies.size ≤ i := by omega
      simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt lt),Array.getElem?_eq_none hi]
    exact ⟨unchanged eq,by simp [choose,eq]⟩
  refine ⟨ok.1.1.2,⟨ok.1.2.1,size,?_⟩,?_⟩
  · intro i
    obtain ⟨c,h⟩ := each i
    simp only [maps,mask,chart,h,Option.map_some,Option.getD_some]
    exact c.sound
  · intro i
    obtain ⟨c,h⟩ := each i
    simp only [maps,chart,h,Option.map_some,Option.getD_some]
    exact c.blocks

def evaluate (m : Nat) (args : List String) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if accept m args a b then
    return some ((a.bodies.zip b.bodies).filter (fun (x,y) => decide (x ≠ y))).size
  return none

def verify (m : Nat) (args : List String) (left right : IBF.Input) :=
  evaluate m args (readPair args left right)

def cached (m : Nat) (args : List String) (prior : Option Batch.Saved)
    (left right : IBF.Input) : Except String (Option Nat) × Option Batch.Saved :=
  let (inputs,next) := Batch.inputs args prior left right
  (evaluate m args inputs,some next)

theorem cached_eq (m : Nat) (args : List String) (prior : Option Batch.Saved)
    (left right : IBF.Input) :
    (cached m args prior left right).1 = verify m args left right := by
  simp only [cached,verify,Batch.inputs_eq]

variable {left right : IBF.Input} {n : Nat}

theorem decoded (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b := by
  cases hl : readPair args left right <;>
    simp [verify,evaluate,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  by_cases h : accept m args a b
  · exact ⟨a,b,rfl,h⟩
  · simp [h] at ok

theorem binary (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ enabled args ∧
      Matched m args a b (maps m args a b) (mask m args a b) ∧
      (∀ i, Blocks.check a b i (maps m args a b i)) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Stack.Conditions args a (maps m args a b) host (start i x s) →
        Controls b host → Idle b host (mask m args a b) (start i y s) →
        Agreement a b host (mask m args a b) (start i x s) (start i y s) := by
  obtain ⟨a,b,l,pass⟩ := decoded ok
  obtain ⟨on,h,blocks⟩ := accepted pass
  refine ⟨a,b,l,on,h,blocks,?_⟩
  intro H host i x y s entry need control idle
  apply agreement h _ need control idle
  refine ⟨.nil,.pc ?_⟩
  rcases entry with ⟨rfl,rfl⟩ | option
  · exact (h.connections.bodies i).entry
  · exact (h.connections.bodies i).optional.2 _ option

-- Do not change the theorem used by a successful check with an
-- unprojected history. The new fallback is only tried on a miss.
-- Keep the route in the decision, so a later check of literal
-- assumptions can consult exactly the plans used by the proof.
def tagged (r : Except String (Option Nat) × Option Batch.Saved) :=
  (r.1,r.2,true)

def dispatch (m : Nat) (args : List String) (prior : Option Batch.Saved)
    (left right : IBF.Input) : Except String (Option Nat) × Option Batch.Saved × Bool :=
  if m == mode then tagged (cached m args prior left right)
  else
    let (answer,next) := Batch.dispatch m args prior left right
    match answer with
    | .ok none =>
      if m == 4096 && enabled args then tagged (cached m args (some next) left right)
      else (answer,some next,false)
    | _ => (answer,some next,false)

theorem dispatch_sound {prior : Option Batch.Saved}
    (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    if (dispatch m args prior left right).2.2 then verify m args left right = .ok (some n)
    else Exec.verify m args left right = .ok (some n) := by
  unfold dispatch at ok ⊢
  split at ok
  · rename_i direct
    simp only [direct,if_true,tagged,cached_eq] at ok ⊢
    exact ok
  rename_i combined
  rw [if_neg combined]
  generalize job : Batch.dispatch m args prior left right = saved at ok ⊢
  obtain ⟨answer,next⟩ := saved
  have eq := Batch.dispatch_eq m args prior left right
  rw [job] at eq
  rw [← eq]
  cases answer with
  | error => contradiction
  | ok option =>
    cases option with
    | some => exact ok
    | none =>
      simp only at ok ⊢
      split at ok
      · rename_i fallback
        simp only [fallback,if_true,tagged,cached_eq] at ok ⊢
        exact ok
      · simp at ok

end Site.Exec.Jumps
