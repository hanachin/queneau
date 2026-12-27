import experiments.Composition

/-! Check one combined edit in an otherwise unchanged binary. The search
    is just a hint. Validate both uncollapsed windows and their context,
    in addition to the existing mixed-site verifier. -/
namespace Composition
open Flow Flow.Machine Contexts Site

structure Ticket where
  index : Nat
  start : Nat
  plan : Plan
  deriving Repr

def locate (a b : Image) : Option Ticket := do
  let i := (a.bodies.zip b.bodies).findIdx (fun (x,y) => decide (x ≠ y))
  let x ← a.bodies[i]?
  let j := firstDiff x (← b.bodies[i]?) - 4
  let ops := labels x
  let ev := (← ops[j]?).event
  let [.word k] := (← ops[j+1]?).operands | none
  let [.word l] := (← ops[j+2]?).operands | none
  let [.word s] := (← ops[j+3]?).operands | none
  return ⟨i,j,⟨ev,k,l,s⟩⟩

-- Both windows have the same MRI word extent in this fragment. The
-- instructions outside them must agree at the original word offsets.
structure Outside where
  entry : Nat
  ops : Array Op
  deriving DecidableEq

def outside (b : Body) (i n : Nat) : Outside :=
  ⟨(b.code[i]?.map Op.pc).getD b.size,
    b.code.extract 0 i ++ b.code.extract (i+n) b.code.size⟩

def isolated (x : Body) (i n : Nat) : Bool :=
  x.frame.handlers.isEmpty && x.frame.optional.isEmpty &&
    (context x i (i+n) .site).isSome

def matchesSite (t : Ticket) (x y : Body) : Prop :=
  Window x t.start t.plan.old.size = t.plan.old ∧
  Window y t.start t.plan.new.size = t.plan.new ∧
  outside x t.start t.plan.old.size = outside y t.start t.plan.new.size ∧
  isolated x t.start t.plan.old.size ∧ isolated y t.start t.plan.new.size

def matchesFile (args : List String) (a b : Image) (t : Ticket) : Prop :=
  check 4096 args a b ∧
  (∀ j : Fin a.bodies.size, j.val ≠ t.index → a.bodies[j.val]? = b.bodies[j.val]?) ∧
  ∃ x y, a.bodies[t.index]? = some x ∧ b.bodies[t.index]? = some y ∧
    authorized args a.pool x t.plan.message ∧ matchesSite t x y

def certifySite (args : List String) (a b : Image) (t : Ticket) :
    Option { z : Ticket // matchesFile args a b z } :=
  match hx : a.bodies[t.index]?, hy : b.bodies[t.index]? with
  | some x, some y =>
    letI : Decidable (matchesSite t x y) := by unfold matchesSite; infer_instance
    if h : check 4096 args a b ∧
        (∀ j : Fin a.bodies.size, j.val ≠ t.index → a.bodies[j.val]? = b.bodies[j.val]?) ∧
        authorized args a.pool x t.plan.message ∧ matchesSite t x y then
      some ⟨t,h.1,h.2.1,x,y,hx,hy,h.2.2⟩
    else none
  | _, _ => none

def verify (args : List String) (l r : IBF.Input) : Option Ticket :=
  match Site.read l, Site.read r with
  | .ok (some a), .ok (some b) =>
    (locate a b).bind fun t => (certifySite args a b t).map Subtype.val
  | _, _ => none

theorem images {args l r t} (ok : verify args l r = some t) :
    ∃ a b, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      matchesFile args a b t := by
  unfold verify at ok
  split at ok
  · rename_i a b ha hb
    refine ⟨a,b,ha,hb,?_⟩
    cases loc : locate a b with
    | none => simp [loc] at ok
    | some guess =>
      cases cert : certifySite args a b guess with
      | none => simp [loc,cert] at ok
      | some z =>
        simp [loc,cert] at ok
        exact ok ▸ z.property
  · contradiction

-- A common, arbitrary implementation of all unaffected instructions.
-- It can branch, mutate W or leave the method before reaching the site.
variable {W E : Type}

inductive Action (W E : Type) where
  | advance (taken : Bool) (stack : List Value) (world : W)
  | finish (out : Outcome W E)

abbrev Dispatch (W E : Type) := Op → List Value → W → Action W E

inductive Progress (W E : Type) where
  | entry (stack : List Value) (world : W)
  | done (out : Outcome W E)
  | pending (pc : Nat) (stack : List Value) (world : W)
  | invalid

-- O operands live in dest, the other operands are in label.operands.
def fallthrough (op : Op) :=
  op.pc + 1 + op.label.operands.length + (if op.dest.isSome then 1 else 0)

def drive (code : Outside) (dispatch : Dispatch W E) :
    Nat → Nat → List Value → W → Progress W E
  | 0, pc, xs, w => .pending pc xs w
  | n+1, pc, xs, w =>
    if pc = code.entry then .entry xs w else
    match code.ops.find? (fun op => op.pc == pc) with
    | none => .invalid
    | some op =>
      match dispatch op xs w with
      | .finish out => .done out
      | .advance false ys u => drive code dispatch n (fallthrough op) ys u
      | .advance true ys u =>
        match op.dest with
        | none => .invalid
        | some dst => drive code dispatch n dst ys u

def finish (r : Runtime W E) (code : Array Label) : Progress W E → Progress W E
  | .entry xs w =>
    match Site.run (step r) code (.live xs w) with
    | .exit e u => .done (.exit e u)
    | _ => .invalid
  | other => other

def executeBody (r : Runtime W E) (d : Dispatch W E) (b : Body) (i n fuel : Nat) (w : W) :=
  finish r (Window b i n) (drive (outside b i n) d fuel 0 [] w)

-- No premises on entry states that the surrounding code never produces.
def Requires (r : Runtime W E) (d : Dispatch W E) (x : Body) (t : Ticket) (w : W) :=
  ∀ fuel xs u, drive (outside x t.start t.plan.old.size) d fuel 0 [] w = .entry xs u →
    ReadyAt r t.plan u

def Sound (x y : Body) (t : Ticket) : Prop :=
  ∀ {W E : Type} (r : Runtime W E),
    (∀ xs w, ReadyAt r t.plan w →
      Ends (Site.run (step r) (Window x t.start t.plan.old.size) (.live xs w))
           (Site.run (step r) (Window y t.start t.plan.new.size) (.live xs w))) ∧
    ∀ (d : Dispatch W E) w, Requires r d x t w → ∀ fuel,
      executeBody r d x t.start t.plan.old.size fuel w =
      executeBody r d y t.start t.plan.new.size fuel w

theorem site_sound {x y t} (h : matchesSite t x y) : Sound x y t := by
  obtain ⟨old,new,common,_⟩ := h
  intro W E r
  constructor
  · intro xs w ready
    rw [old,new]
    exact composed r t.plan w xs ready
  · intro d w ready fuel
    unfold executeBody
    rw [old,new,← common]
    cases reached : drive (outside x t.start t.plan.old.size) d fuel 0 [] w with
    | entry xs u =>
      obtain ⟨e,z,a,b⟩ := composed r t.plan u xs (ready _ _ _ reached)
      simp [finish,a,b]
    | _ => simp only [finish]

theorem binary_sound {args l r t} (ok : verify args l r = some t) :
    ∃ a b x y, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Evidence 4096 args a b ∧
      (∀ j : Fin a.bodies.size, j.val ≠ t.index → a.bodies[j.val]? = b.bodies[j.val]?) ∧
      a.bodies[t.index]? = some x ∧ b.bodies[t.index]? = some y ∧
      matchesSite t x y ∧ Sound x y t := by
  obtain ⟨a,b,left,right,checked,rest,x,y,hx,hy,_,h⟩ := images ok
  exact ⟨a,b,x,y,left,right,evidence checked,rest,hx,hy,h,site_sound h⟩

end Composition
