import NumberAdmission
import FrameFile

/-! Join disjoint changes by ISeq index in the *two* input images.
    Search may supply a different kind of plan for each body. All
    selected plans go through one instruction and call-stack checker.
    There are no intermediate images or projected observations. -/
namespace Site.Exec.Stack.Composed
open Flow Flow.Machine

def mode : Nat := 1073741824

-- In addition to linking every entry and edge, require the relation
-- to be one-to-one in both directions. No matching by method name.
def orderedFrom (x y : Nat) : Plan → Bool
  | [] => true
  | t :: ts => x ≤ t.x && y ≤ t.y && orderedFrom (t.x+1) (t.y+1) ts

private theorem lower {x y : Nat} {w : Plan} (ok : orderedFrom x y w)
    {u : Point} (mem : u ∈ w) : x ≤ u.x ∧ y ≤ u.y := by
  induction w generalizing x y with
  | nil => contradiction
  | cons t ts ih =>
    simp only [orderedFrom,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ok.1
    · have := ih ok.2 rest
      omega

theorem unique {x y : Nat} {w : Plan} (ok : orderedFrom x y w)
    {t u : Point} (l : t ∈ w) (r : u ∈ w) (eq : t.x = u.x ∨ t.y = u.y) : t = u := by
  induction w generalizing x y with
  | nil => contradiction
  | cons v vs ih =>
    have next := (Bool.and_eq_true_iff.mp ok).2
    rcases List.mem_cons.mp l with rfl | tailL <;> rcases List.mem_cons.mp r with rfl | tailR
    · rfl
    · have := lower next tailR
      omega
    · have := lower next tailL
      omega
    · exact ih next tailL tailR

def Unambiguous (w : Plan) : Prop :=
  ∀ x y j k, links w x y → links w j k → (x = j ∨ y = k) → x = j ∧ y = k

theorem unambiguous {w : Plan} (ok : orderedFrom 0 0 w) : Unambiguous w := by
  intro x y j k h g eq
  by_cases blank : w.isEmpty
  · simp only [links,blank,if_true,beq_iff_eq] at h g
    omega
  simp only [links,if_neg blank] at h g
  obtain ⟨t,l,rfl,rfl⟩ := link_iff.mp h
  obtain ⟨u,r,rfl,rfl⟩ := link_iff.mp g
  rw [unique ok l r eq]
  exact ⟨rfl,rfl⟩

-- A frame proposal is not a license to skip a range of instructions.
-- Accept only an isolated putnil/leave behind a matching leave. Retain
-- that leave, its event and its saved PC in the execution proof.
private def structural (p : Pool) (x y : Body) : Option (Plan × Nat) := do
  let spans ← Frames.propose x y
  guard (Frames.edited spans && Frames.validate p x y spans)
  let plan ← spans.mapM fun t => do
    let part ← match t.change with
      | .same => some Part.same
      | .endPC => some .endPC
      | .tail _ e => some (.terminal e)
      | .shift .. => none
    return Point.mk t.x t.y part
  return (plan,8)

def isTail (t : Point) :=
  match t.part with
  | .terminal _ => true
  | _ => false

-- Use the actual next pair of PCs. In particular the positions of the
-- left and right leaves can differ after an earlier law in the body.
def span (plan : Plan) (x y e : Nat) : Frames.Span :=
  if link plan (x+3) (y+1) then ⟨x,y,x+3,y+1,.tail true e⟩
  else ⟨x,y,x+1,y+3,.tail false e⟩

-- Endpoints of the non-structural regions accepted by checkUsing.
-- The two words of a consumed conditional belong to its region.
def finish : Part → Option (Nat × Nat)
  | .law _ _ u v | .guard _ _ _ u v | .read _ _ _ u v | .skip _ u v
  | .identity _ u v => some (u,v)
  | .observed c u v =>
    let n := if c.consumer.mark == .conditional then 2 else 0
    some (u+n,v+n)
  | _ => none

-- Half-open regions may touch. Checking only the starting PCs would
-- not exclude an earlier edit whose end crosses the retained leave.
def apart (s : Frames.Span) (z : Point) :=
  !needsContract z.part || (finish z.part).any fun (u,v) =>
    decide (z.x < u ∧ z.y < v ∧ (u ≤ s.x ∧ v ≤ s.y ∨ s.u ≤ z.x ∧ s.v ≤ z.y))

def tailsOK (p : Pool) (x y : Body) (plan : Plan) :=
  plan.all fun t => match t.part with
    | .terminal e =>
      let s := span plan t.x t.y e
      link plan s.u s.v && Frames.checkUsing (fetch x) (fetch y) p x y (link plan) s &&
        plan.all (fun z => decide (z.x ≤ t.x ∧ z.y ≤ t.y ∨ s.u ≤ z.x ∧ s.v ≤ z.y) && apart s z)
    | _ => true

private def ordinary (args : List String) (p : Pool) (x y : Body) : Option (Plan × Nat) := do
  guard (differs x y)
  let cert ← certifyWithTails args p x y
  guard (cert.used != 0 && cert.used &&& 8 == 0)
  let plan ← schedule x y cert.hints
  return (plan, if plan.any isTail then cert.used ||| 8 else cert.used)

structure Pick (args : List String) (a b : Image) (i : Nat) where
  plan : Plan
  used : Nat
  sound : Pair 4096 args a.pool (atIndex a i) (atIndex b i) plan
  blocks : Blocks.check a b i plan
  order : orderedFrom 0 0 plan
  tails : tailsOK a.pool (atIndex a i) (atIndex b i) plan

private def unchanged {args : List String} {a b : Image} {i : Nat}
    (same : atIndex a i = atIndex b i) : Pick args a b i :=
  ⟨[],0,by rw [same]; exact .same,by simp [Blocks.check],rfl,rfl⟩

def choose (args : List String) (a b : Image) (i : Nat) : Option (Pick args a b i) := do
  let x := atIndex a i
  let y := atIndex b i
  if eq : x = y then return unchanged eq
  let (plan,bits) ← ordinary args a.pool x y <|> structural a.pool x y
  if ok : Index.validate 4096 args a.pool x y plan ∧ Blocks.check a b i plan ∧
      orderedFrom 0 0 plan ∧ tailsOK a.pool x y plan then
    return ⟨plan,bits,.changed (sound ((Index.validate_eq ..) ▸ ok.1)),ok.2.1,ok.2.2.1,ok.2.2.2⟩
  else none

open NumberAdmission (covered Justified Inputs)

def maps (args : List String) (a b : Image) : Maps :=
  let terms := NumberAdmission.search args a b
  fun i => ((choose terms a b i).map Pick.plan).getD []

def parentOK (a b : Image) (i : Nat) :=
  decide (Blocks.parent a i = Blocks.parent b i) &&
    (Blocks.parent a i).all fun j => decide (j < i)

private def rowsOK (args : List String) (a b : Image) :=
  let terms := NumberAdmission.search args a b
  let rows := (List.range a.bodies.size).map fun i => (choose terms a b i).map fun c => (c.used,c.plan)
  rows.all Option.isSome &&
    rows.any (fun row => ((row.map Prod.snd).getD []).any isTail) &&
    rows.any (fun row => ((row.map Prod.snd).getD []).any (needsContract ·.part)) &&
    familiesOK 4096 a b (rows.map (·.map Prod.fst))

-- Cheap rejection before searching for laws. Most rejected pairs have
-- no extra return in any changed body. This cannot authorize an edit.
private def possible (x : Body) : Bool := Id.run do
  for i in [:x.code.size] do
    if x.code[i]?.any (·.label.opcode == "leave") &&
       x.code[i+1]?.any (·.label.opcode == "putnil") &&
       x.code[i+2]?.any (·.label.opcode == "leave") then return true
  return false

private def candidate (a b : Image) :=
  (a.bodies.zip b.bodies).any fun (x,y) => decide (x ≠ y) && (possible x || possible y)

def accept (args : List String) (a b : Image) :=
  !args.isEmpty && decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size) &&
    candidate a b && (List.range a.bodies.size).all (parentOK a b) && rowsOK args a b &&
    Compatibility.approved (NumberAdmission.search args a b) a (maps args a b) &&
    covered args a b (obligations (maps args a b))

variable {args : List String} {a b : Image} {i n : Nat} {left right : IBF.Input}
  {H : Type} {host : Host H}

structure Checked (args : List String) (a b : Image) : Prop where
  terminal : ∃ i < a.bodies.size, ∃ t ∈ maps args a b i, isTail t
  contract : ∃ i < a.bodies.size, ∃ t ∈ maps args a b i, needsContract t.part
  linked : LinkedImage 4096 (NumberAdmission.search args a b) a b (maps args a b)
  parents : ∀ j, j < a.bodies.size → parentOK a b j
  blocks : ∀ j, Blocks.check a b j (maps args a b j)
  uniquePC : ∀ j, Unambiguous (maps args a b j)
  tails : ∀ j, tailsOK a.pool (atIndex a j) (atIndex b j) (maps args a b j)
  justified : Justified args a b (obligations (maps args a b))

theorem checked (ok : accept args a b) : Checked args a b := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,pool,size⟩,_⟩,parents⟩,rows⟩,_⟩,cover⟩ := ok
  simp only [rowsOK,Bool.and_eq_true,List.all_map,List.all_eq_true,List.any_map,List.any_eq_true,
    Function.comp_apply,Option.isSome_map,List.mem_range] at rows
  have missingEq (j : Nat) (hi : ¬j < a.bodies.size) : atIndex a j = atIndex b j := by
    have hj : b.bodies.size ≤ j := by omega
    simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt hi),Array.getElem?_eq_none hj]
  have each (j : Nat) : ∃ c, choose (NumberAdmission.search args a b) a b j = some c := by
    by_cases lt : j < a.bodies.size
    · exact Option.isSome_iff_exists.mp (rows.1.1.1 j lt)
    have eq := missingEq j lt
    exact ⟨unchanged eq,by simp [choose,eq]⟩
  refine ⟨?_,?_,⟨pool,size,?_⟩,parents,?_,?_,?_,NumberAdmission.justified cover ?_⟩
  · simpa [maps,Option.map_map,Function.comp_def] using rows.1.1.2
  · simpa [maps,Option.map_map,Function.comp_def] using rows.1.2
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,h,Option.map_some,Option.getD_some] using c.sound
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,h,Option.map_some,Option.getD_some] using c.blocks
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,h,Option.map_some,Option.getD_some] using unambiguous c.order
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,h,Option.map_some,Option.getD_some] using c.tails
  · intro j t mem
    apply Classical.byContradiction
    intro hi
    simp [obligations,maps,choose,missingEq j hi,unchanged] at mem

-- A checked tail is never an entry into a second edit, even if an
-- earlier rewrite changed instruction lengths in the same method.
theorem return_site (ev : Checked args a b) {t : Point} {e : Nat}
    (mem : t ∈ maps args a b i) (kind : t.part = .terminal e) :
    let w := maps args a b i
    let x := atIndex a i
    let y := atIndex b i
    let s := span w t.x t.y e
    Terminal.check x y (link w) t.x t.y e ∧ link w s.u s.v ∧
    Frames.isolated x t.x s.u ∧ Frames.isolated y t.y s.v ∧
    (∃ side, Frames.suffix (fetch x) t.x s.u e side ∧ Frames.suffix (fetch y) t.y s.v e (!side)) ∧
    ∀ z ∈ w, z.x ≤ t.x ∧ z.y ≤ t.y ∨ s.u ≤ z.x ∧ s.v ≤ z.y := by
  have atSite := List.all_eq_true.mp (ev.tails i) t mem
  simp only [kind,span] at atSite ⊢
  split at atSite <;> rename_i dir
  all_goals
    simp only [dir,if_true,Frames.checkUsing,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq] at atSite ⊢
    obtain ⟨⟨exitPC,⟨⟨⟨⟨old,new⟩,l⟩,r⟩,leave⟩⟩,outside⟩ := atSite
    exact ⟨leave,exitPC,l,r,⟨_,old,new⟩,fun z hz => (outside z hz).1⟩

theorem disjoint_of_tails {p : Pool} {l r : Body} {w : Plan} (tails : tailsOK p l r w)
    {t z : Point} {e : Nat}
    (mem : t ∈ w) (kind : t.part = .terminal e)
    (other : z ∈ w) (need : needsContract z.part) :
    let s := span w t.x t.y e
    ∃ u v, finish z.part = some (u,v) ∧ z.x < u ∧ z.y < v ∧
      (u ≤ s.x ∧ v ≤ s.y ∨ s.u ≤ z.x ∧ s.v ≤ z.y) := by
  have h := List.all_eq_true.mp tails t mem
  simp only [kind,Bool.and_eq_true,List.all_eq_true] at h
  have sep := (h.2 z other).2
  simp only [apart,need,Bool.not_true,Bool.false_or] at sep
  cases stop : finish z.part with
  | none => simp [stop] at sep
  | some ends =>
    obtain ⟨u,v⟩ := ends
    simp only [stop,Option.any,decide_eq_true_eq] at sep
    exact ⟨u,v,rfl,sep⟩

theorem disjoint (ev : Checked args a b) {t z : Point} {e : Nat}
    (mem : t ∈ maps args a b i) (kind : t.part = .terminal e)
    (other : z ∈ maps args a b i) (need : needsContract z.part) :
    let s := span (maps args a b i) t.x t.y e
    ∃ u v, finish z.part = some (u,v) ∧ z.x < u ∧ z.y < v ∧
      (u ≤ s.x ∧ v ≤ s.y ∨ s.u ≤ z.x ∧ s.v ≤ z.y) :=
  disjoint_of_tails (ev.tails i) mem kind other need

-- A name found during proposal search does not grant a law in any
-- other method. Every undeclared law has a receipt for these exact PCs.
theorem receipt (ev : Checked args a b) {t : Point}
    (mem : t ∈ maps args a b i) (other : NumberAdmission.ordinary args a i t = false) :
    ∃ q, NumberEvidence.identify args a b i t = some q ∧
      NumberEvidence.Valid args a b i t q := by
  apply ev.justified _ other
  apply List.mem_filter.mpr
  refine ⟨mem,?_⟩
  cases kind : t.part <;> simp [NumberAdmission.ordinary,kind,needsContract] at other ⊢

def evaluate (args : List String) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if accept args a b then return some (Frames.count a b)
  return none

def verify (args : List String) (left right : IBF.Input) :=
  evaluate args (readPair args left right)

def dispatch (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let (inputs,next) := Batch.inputs args prior left right
  (evaluate args inputs,some next)

theorem dispatch_eq (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    (dispatch args prior left right).1 = verify args left right := by
  simp only [dispatch,verify,Batch.inputs_eq]

theorem decoded (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept args a b ∧ n = Frames.count a b := by
  cases h : readPair args left right <;>
    simp [verify,evaluate,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · exact ⟨a,b,rfl,by assumption,by cases ok; rfl⟩
  · cases ok

theorem binary (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ n = Frames.count a b ∧ Checked args a b ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a b (obligations (maps args a b)) host (start i x s) →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,h,pass,count⟩ := decoded ok
  have ev := checked pass
  refine ⟨a,b,h,count,ev,?_⟩
  intro H host i x y s first facts
  exact NumberAdmission.run_linked ev.linked first
    (fun init => NumberAdmission.conditions_of_justified ev.justified init facts)

theorem entry {α} (f : Context.Scheme α) (ok : accept args a b)
    {x y : Nat} {s : State H} {cs : List (Context.Claim α)}
    (row : f.gather (NumberAdmission.search args a b) a (maps args a b) i = some cs)
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a host) (given : f.Holds (NumberAdmission.search args a b) a host s x cs) :
    Agreement a b host (start i x s) (start i y s) :=
  NumberAdmission.run_linked (checked ok).linked first (fun init => (f.conditions row init calls given).restrict)

theorem file {α} (f : Context.Scheme α) (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept args a b ∧
      ∀ rows, f.inventory (NumberAdmission.search args a b) a (maps args a b) = some rows →
        rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
        ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
          ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
            ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
            Scope.Opaque a host → f.Holds (NumberAdmission.search args a b) a host s x cs →
            Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,h,pass,_⟩ := decoded ok
  refine ⟨a,b,h,pass,?_⟩
  intro rows inventory
  obtain ⟨size,gather⟩ := f.indexed inventory
  refine ⟨size,size.trans (checked pass).linked.size,?_⟩
  intro i bound
  have row := List.getElem?_eq_getElem (l := rows) (i := i) (by omega)
  refine ⟨_,row,?_⟩
  intro H host x y s first calls given
  exact entry f pass ((gather i bound).trans row) first calls given

end Site.Exec.Stack.Composed
