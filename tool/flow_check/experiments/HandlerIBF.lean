import experiments.Handlers
import experiments.BranchIBF

/-! Closed IBF fragment. Check both child ISeqs, the
    inline cleanup, the branch edges and every catch entry (including
    retry, although throwing TAG_RETRY is not part of these semantics). -/
namespace Handlers
open Site
open Flow (Label)

def invoke (mid : Nat) : Label := ⟨"send",0,[.call (mid+1) 28 0 [],.word 0]⟩

def callId (pool : Pool) (op : Label) : Option Nat := do
  let [.call (mid+1) ..,.word 0] := op.operands | none
  guard (sym pool mid).isSome
  return mid

def child (a : Image) (parent id kind : Nat) : Option Body := do
  guard (id > 0)
  let b ← a.bodies[id-1]?
  guard (b.frame.metadata[0]? == some kind && b.frame.metadata[11]? == some (parent+1) &&
    b.frame.handlers.isEmpty && b.frame.optional.isEmpty && b.frame.locals.size == 1)
  return b

def rethrow := #[word "getlocal_WC_0" 3,word "throw" 0]

def filterOf (pool : Pool) (b : Body) (l : Label) : Option Filter := do
  match l with
  | ⟨"opt_getconstant_path",0,[.word 0]⟩ => return .named (← pathName pool b l)
  | ⟨"putobject",0,[.word i]⟩ =>
    -- MRI 4.1.0preview2 T_CLASS, IBF_OBJECT_CLASS_STANDARD_ERROR
    guard (pool[i]? = some ⟨2,#[2],ByteArray.empty⟩)
    return .standard
  | _ => none

def rescueWith (a : Image) (i id : Nat) (extra : Array Label) (miss : Nat) : Option Rescue := do
  let b ← child a i id 4
  let ops := labels b
  let load ← ops[1]?
  let klass ← filterOf a.pool b load
  let mid ← callId a.pool (← ops[5]?)
  guard ((← b.code[3]?).dest == some miss)
  guard (ops = #[word "getlocal_WC_0" 3, load, word "checkmatch" 3,
    plain "branchunless", plain "putself" 16384, invoke mid] ++ extra ++ #[plain "leave"] ++ rethrow)
  return ⟨id,klass,mid⟩

def rescueInfo (a : Image) (i id : Nat) := rescueWith a i id #[] 13

def cleanupCode (mid : Nat) := #[plain "putself",invoke mid,plain "pop"]

def ensureInfo (a : Image) (i id : Nat) : Option Ensure := do
  let b ← child a i id 5
  let mid ← callId a.pool (← (labels b)[1]?)
  guard (labels b = cleanupCode mid ++ rethrow)
  return ⟨id,mid⟩

def shapeHint (a : Image) (i : Nat) (raw : Array Nat) : Option Shape := do
  let r ← if raw[1]? == some 3 then some <$> rescueInfo a i (← raw[0]?) else pure none
  let j := if r.isSome then 12 else 0
  let f ← if raw[j+1]? == some 5 then some <$> ensureInfo a i (← raw[j]?) else pure none
  guard (r.isSome || f.isSome)
  return ⟨r,f⟩

def epilogue (s : Shape) : Array Label :=
  (if s.rescue.isSome then #[plain "nop"] else #[]) ++
    ((s.ensure.map fun f => cleanupCode f.mid).getD #[]) ++ #[Branches.leave]

def window (b : Body) (event : Nat) (tail : Array Label) (base : Nat := 0) : Option (Region × Nat) := do
  let ops := labels b
  let i ← ops.findIdx? (fun op => op.opcode == "putself")
  let j ← ops.findIdx? (fun op => op.opcode == "jump")
  guard (i < j)
  let stop := (← b.code[j+2]?).pc
  guard (base < stop)
  guard ((← b.code[j]?).dest == some stop)
  guard (ops.extract j ops.size = #[plain "jump",plain "putnil"] ++ tail)
  let gate ← Branches.treeAt event b (← b.code[i]?).pc (← b.code[j+1]?).pc 9 base
  return ⟨⟨gate,ops.extract i j⟩,stop-base⟩

def decode (a : Image) (index : Nat) : Option Program := do
  let b ← a.bodies[index]?
  guard (b.frame.optional.isEmpty && b.frame.metadata[0]? == some 1)
  let s ← shapeHint a index b.frame.handlers
  let (body,stop) ← window b 8 (epilogue s)
  guard (b.frame.handlers == table s stop)
  return ⟨body,s,stop⟩

def hint (b : Body) : Option Branches.Plan := do
  let b := if (labels b)[0]? = some (plain "nop" 256)
    then {b with code := b.code.extract 1 b.code.size} else b
  let i ← (labels b).findIdx? (fun op => op.opcode == "putself")
  return ⟨← Branches.gateHint b i,← Branches.armHint b i,none⟩

def frameOnly (b : Body) := {b with frame := {b.frame with handlers := #[]}}

-- The body decoder and table layout depend on the enclosing scope.
-- Everything outside the edited body must match in both experiments.
namespace Pair

structure Spec (S : Type) where
  readBody : Image → Nat → Option (Protected S)
  raw : S → Nat → Array Nat
  allow : List String → S → Bool
  plan : Body → Option Branches.Plan := hint
  policy : List String → Pool → Body → Branches.Plan → S → Bool :=
    fun args pool b p _ => Branches.policy args pool b p
  makeRegion : Branches.Plan → Bool → Region := region

variable {S : Type}

structure Ticket (S : Type) where
  index : Nat
  plan : Branches.Plan
  shape : S
  left : Nat
  right : Nat

def Ticket.program (t : Ticket S) (after : Bool)
    (makeRegion : Branches.Plan → Bool → Region := region) : Protected S :=
  ⟨makeRegion t.plan after,t.shape,if after then t.right else t.left⟩

variable (spec : Spec S)

def Checked (a : Image) (x : Body) (i : Nat) (p : Protected S) : Prop :=
  0 < p.stop ∧ x.frame.handlers = spec.raw p.shape p.stop ∧ spec.readBody a i = some p

variable [DecidableEq S]

instance (a x i p) : Decidable (Checked spec a x i p) := by unfold Checked; infer_instance

def Covered (args : List String) (a b : Image) (t : Ticket S) : Prop :=
  a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧
  (∀ j : Fin a.bodies.size, j.val ≠ t.index → a.bodies[j.val]? = b.bodies[j.val]?) ∧
  ∃ x y, a.bodies[t.index]? = some x ∧ b.bodies[t.index]? = some y ∧
    Branches.sameFrame (frameOnly x) (frameOnly y) ∧ spec.policy args a.pool x t.plan t.shape ∧
    spec.allow args t.shape ∧
    Checked spec a x t.index (t.program false spec.makeRegion) ∧ Checked spec b y t.index (t.program true spec.makeRegion)

def certify (args : List String) (a b : Image) : Option {t : Ticket S // Covered spec args a b t} := do
  let i := (a.bodies.zip b.bodies).findIdx (fun (x,y) => decide (x ≠ y))
  match hx : a.bodies[i]?, hy : b.bodies[i]? with
  | some x, some y =>
    let p ← spec.plan x
    let l ← spec.readBody a i
    let r ← spec.readBody b i
    let t : Ticket S := ⟨i,p,l.shape,l.stop,r.stop⟩
    if h : a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧
        (∀ j : Fin a.bodies.size, j.val ≠ i → a.bodies[j.val]? = b.bodies[j.val]?) ∧
        Branches.sameFrame (frameOnly x) (frameOnly y) ∧ spec.policy args a.pool x p t.shape ∧
        spec.allow args t.shape ∧
        Checked spec a x i (t.program false spec.makeRegion) ∧ Checked spec b y i (t.program true spec.makeRegion) then
      return ⟨t,h.1,h.2.1,h.2.2.1,x,y,hx,hy,h.2.2.2⟩
    else none
  | _, _ => none

def verify (args : List String) (l r : IBF.Input) : Option (Ticket S) :=
  match Site.read l, Site.read r with
  | .ok (some a), .ok (some b) => (certify spec args a b).map Subtype.val
  | _, _ => none

theorem images {args l r t} (ok : verify spec args l r = some t) :
    ∃ a b, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Covered spec args a b t := by
  unfold verify at ok
  split at ok
  · rename_i a b ha hb
    refine ⟨a,b,ha,hb,?_⟩
    cases cert : certify spec args a b with
    | none => simp [cert] at ok
    | some z =>
      simp [cert] at ok
      exact ok ▸ z.property
  · contradiction

end Pair

abbrev Ticket := Pair.Ticket Shape
def spec : Pair.Spec Shape where
  readBody := decode
  raw := table
  allow := fun _ _ => true
abbrev verify := Pair.verify spec
abbrev Covered := Pair.Covered spec

theorem binary_sound {args l r t} (ok : verify args l r = some t) :
    ∃ a b u v, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Covered args a b t ∧ decode a t.index = some u ∧ decode b t.index = some v ∧
      0 < u.stop ∧ 0 < v.stop ∧
      ∀ {W E : Type} (c : Callbacks W E) (env : Branches.Env W E) w, Branches.Requires env t.plan w →
        ∀ i j, 0 < i → i ≤ u.stop → 0 < j → j ≤ v.stop →
          ∃ o, run c env u i w = some o ∧ run c env v j w = some o := by
  obtain ⟨a,b,ha,hb,h⟩ := Pair.images spec ok
  obtain ⟨_,_,_,_,_,_,_,⟨nl,_,du⟩,⟨nr,_,dv⟩⟩ := h.2.2.2
  exact ⟨a,b,_,_,ha,hb,h,du,dv,nl,nr,fun c env w ready _ _ li hi lj hj =>
    composed c env t.plan t.shape w ready li hi lj hj⟩

end Handlers
