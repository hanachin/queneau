import experiments.Repeat
import experiments.NestedIBF

/-! Only the verified catch-table layout is accepted. In particular
    retry resumes at the protected entry. A block redo also reruns
    the optional guard preceding that entry. -/
namespace Repeat
open Site Handlers
open Flow (Label)

def Restart.name : Restart → String
  | .retry => "retry"
  | .redo => "redo"

def Rule.name (q : Rule) :=
  q.jump.name ++ match q.form with
  | .bare => ""
  | .always => "-after-call"
  | .guarded => "-if"

def restart (l : Label) : Option Restart :=
  if l = word "throw" 4 then some .retry
  else if l = word "throw" 32773 then some .redo
  else none

def repeating (a : Image) (i id : Nat) : Option (Rescue × Rule) := do
  let b ← child a i id 4
  let ops := labels b
  if ops[4]? = some (plain "putnil" 16384) then
    let load ← ops[1]?
    let klass ← filterOf a.pool b load
    let op ← ops[5]?
    let jump ← restart op
    guard ((← b.code[3]?).dest == some 12)
    guard (ops = #[word "getlocal_WC_0" 3,load,word "checkmatch" 3,plain "branchunless",
      plain "putnil" 16384,op,plain "leave"] ++ rethrow)
    -- No recover send in this variant. Its mid is never dispatched.
    return (⟨id,klass,0⟩,⟨jump,.bare⟩)
  let op ← ops[8]?
  let jump ← restart op
  if ops[6]? = some (plain "pop") then
    let h ← rescueWith a i id #[plain "pop",plain "putnil",op] 17
    return (h,⟨jump,.always⟩)
  guard ((← b.code[6]?).dest == some 18)
  let extra := #[plain "branchunless",plain "putnil",op,plain "leave",plain "putnil"]
  let h ← rescueWith a i id extra 20
  return (h,⟨jump,.guarded⟩)

def clause (a : Image) (i id fid : Nat) : Option Clause := do
  if let some (h,rule) := repeating a i id then
    let (f,action) ← Nested.cleanupInfo a i fid
    return ⟨⟨h,.value,f,action⟩,some rule⟩
  return ⟨← Nested.layer a i id fid,none⟩

def hasHeader (b : Body) : Bool :=
  (labels b)[0]? == some (plain "nop" 256) && (labels b)[1]? == some (plain "putself")

-- Removing the prefix only changes the search window. Keep absolute
-- PCs for validating both the forward branch and the backward jump.
def stripHeader (b : Body) : Body :=
  if hasHeader b then {b with code := b.code.extract 5 b.code.size} else b

def readHeader (a : Image) (b : Body) : Option (Option Nat) := do
  unless hasHeader b do return none
  let ops := labels b
  let mid ← callId a.pool (← ops[2]?)
  guard (ops.extract 0 5 = #[plain "nop" 256,plain "putself",
    ⟨"send",0,[.call (mid+1) 20 0 [],.word 0]⟩,plain "branchunless",plain "jump"])
  guard ((← b.code[3]?).dest == some 9 && (← b.code[4]?).dest == some 1)
  return some mid

def decode (a : Image) (i : Nat) : Option Program := do
  let b ← a.bodies[i]?
  guard (b.frame.optional.isEmpty && b.frame.metadata.extract 0 4 == #[2,1,2,2])
  let (visit,finish) ← Nested.caller a i b
  let cs ← Nested.scanLayers clause a i b.frame.handlers
  let s : Scope := ⟨cs,visit,finish,← readHeader a b⟩
  if s.first == 1 then guard ((labels b)[0]? = some (plain "nop" 256))
  let (body,stop) ← window (stripHeader b) 256 (Nested.epilogue s.layout.layers) s.base
  guard (b.frame.handlers == s.table stop)
  return ⟨body,s,stop⟩

-- Bind an input declaration to both the yielding method and the
-- actual positional parameter read by the condition. A call-return
-- contract or a same-named temporary cannot serve as evidence.
def parameter (pool : Pool) (b : Body) (g : Branches.Gate) : Option String := do
  guard (b.frame.locals.size + 2 - g.slot < 2)
  let name ← producer pool b (word "getlocal_WC_0" g.slot)
  guard (!name.isEmpty && !name.contains ':')
  return name

def inputKey (visit name : String) (truthy : Bool) :=
  (if truthy then "yield-truthy:" else "yield-non-false:") ++ visit ++ ":" ++ name

def permits (args : List String) (visit name : String) (saved : Option Nat) : Bool :=
  args.contains (inputKey visit name true) ||
    (saved.isSome && args.contains (inputKey visit name false))

def inputAllowed (args : List String) (pool : Pool) (b : Body) (g : Branches.Gate) (s : Scope) : Bool :=
  (parameter pool b g).any fun name => permits args s.visit name g.saved

def spec : Pair.Spec Scope where
  readBody := decode
  raw := Scope.table
  plan := fun b => hint (stripHeader b)
  allow := fun args s => args.contains ("sync-yield:" ++ s.visit)
  policy := fun args pool b p s =>
    Branches.policy args pool b p && inputAllowed args pool b p.gate s

abbrev Ticket := Pair.Ticket Scope
abbrev verify := Pair.verify spec

theorem named_call {args l r t} (ok : verify args l r = some t) :
    ("sync-yield:" ++ t.shape.visit) ∈ args := by
  obtain ⟨_,_,_,_,h⟩ := Pair.images spec ok
  obtain ⟨_,_,_,_,_,_,allow,_⟩ := h.2.2.2
  simpa [spec] using allow

-- The final redo row in the actual decoded table restores the block
-- entry. No earlier ensure is still active at this PC.
theorem checked_redo {a x i p} (ok : Pair.Checked spec a x i p) :
    let ls := p.shape.layout.layers
    Nested.lookup ls p.stop (lastPC ls p.stop) false = none ∧
      redoTarget x.frame.handlers (p.shape.base + lastPC ls p.stop) = some p.shape.first := by
  rw [ok.2.1]
  have le : p.shape.first ≤ p.shape.base := by
    unfold Scope.base Scope.first
    split <;> simp
  exact redo_target _ le ok.1

theorem binary_sound {args l r t} (ok : verify args l r = some t) :
    ∃ a b u v, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Pair.Covered spec args a b t ∧ decode a t.index = some u ∧ decode b t.index = some v ∧
      0 < u.stop ∧ 0 < v.stop ∧
      ∀ {W E : Type} (rt : Runtime W E) (env : Branches.Env W E) w,
        Requires rt env u t.plan w → Agreement rt env u v w := by
  obtain ⟨a,b,ha,hb,h⟩ := Pair.images spec ok
  obtain ⟨_,_,_,_,_,_,_,⟨nl,_,du⟩,⟨nr,_,dv⟩⟩ := h.2.2.2
  exact ⟨a,b,_,_,ha,hb,h,du,dv,nl,nr,fun rt env w ready =>
    all_rounds rt env t.plan t.shape w nl nr ready⟩

end Repeat
