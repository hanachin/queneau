import experiments.Branches
import experiments.CompositionIBF

/-! Development-only recognizer for a whole method. Reconstruct both
    paths from physical IBF destinations before matching the proved trees.
    Matching label sequences alone would lose the distinction between a
    jump to the next test and one directly to the false arm. -/
namespace Branches
open Site
open Flow (Label)

def localSlot (b : Body) (i : Nat) := 3 ≤ i && i < b.frame.locals.size + 3

-- The longest supported path has nine instructions. Only forward edges
-- within the condition or to the two arm entries are allowed.
def treeAt (event : Nat) (b : Body) (yes no : Nat) : Nat → Nat → Option Code
  | fuel, pc => do
    if pc == yes then return .arm true
    if pc == no then return .arm false
    guard (pc < yes)
    let n+1 := fuel | none
    let op ← b.code.find? (fun op => op.pc == pc)
    guard (op.label.event == (if pc == 0 then event else 0))
    let next ← treeAt event b yes no n (Composition.fallthrough op)
    match op.label.opcode, op.label.operands, op.dest with
    | "getlocal_WC_0", [.word i], none => guard (localSlot b i); return .load i next
    | "setlocal_WC_0", [.word i], none => guard (localSlot b i); return .store i next
    | "dup", [], none => return .dup next
    | "pop", [], none => return .pop next
    | "send", [.call (i+1) 16 0 [],.word 0], none => return .call i next
    | name, [], some dst =>
      guard (pc < dst && ["branchunless","branchnil"].contains name)
      return .test name (← treeAt event b yes no n dst) next
    | _, _, _ => none

def tree := treeAt 8

def starts (b : Body) : Option (Nat × Nat) := do
  let yes ← b.code.findIdx? (fun op => op.label.opcode == "putself")
  let j ← b.code.findIdx? (fun op => op.label.opcode == "leave")
  guard (yes < j && j+1 < b.code.size)
  return (yes,j+1)

def decode (b : Body) : Option Program := do
  guard (b.frame.handlers.isEmpty && b.frame.optional.isEmpty &&
    b.frame.metadata[0]? == some 1)
  let (i,j) ← starts b
  let g ← tree b (← b.code[i]?).pc (← b.code[j]?).pc 9 0
  return ⟨g, (labels b).extract i j, (labels b).extract j b.code.size⟩

-- Candidate extraction is not a proof. Recheck every operation, event,
-- slot and call operand against both complete decoded programs below.
def armHint (b : Body) (i : Nat) : Option Composition.Plan := do
  let ops := labels b
  let event := (← ops[i]?).event
  let [.word k] := (← ops[i+1]?).operands | none
  let [.word l] := (← ops[i+2]?).operands | none
  let [.word s] := (← ops[i+3]?).operands | none
  return ⟨event,k,l,s⟩

def gateHint (b : Body) (i : Nat) : Option Gate := do
  let ops := labels b
  let [.word s] := (← ops[0]?).operands | none
  let saved ← match i with
    | 5 => pure none
    | 9 => do
      let [.word t] := (← ops[6]?).operands | none
      pure (some t)
    | _ => none
  let [.call (mid+1) ..,.word 0] := (← ops[if i == 5 then 3 else 5]?).operands | none
  return ⟨s,mid,saved⟩

def hint (b : Body) : Option Plan := do
  let (i,j) ← starts b
  let ops := labels b
  let other ← if (← ops[j]?).opcode == "putnil" then pure none else some <$> armHint b j
  return ⟨← gateHint b i,← armHint b i,other⟩

def allowed (args : List String) (pool : Pool) (b : Body) (p : Composition.Plan) :=
  authorized args pool b p.message &&
  authorized args pool b (.exception (p.setup ++ p.message.old) 1)

def policy (args : List String) (pool : Pool) (b : Body) (p : Plan) :=
  args.contains "string-concatenation" && args.contains "exception-construction" &&
  (sym pool p.gate.mid).isSome &&
  allowed args pool b p.yes && p.no.all (allowed args pool b)

-- The interpolation temporary accounts for one extra stack slot.
def sameFrame (a b : Body) :=
  equivalent {a with code := #[], size := 0} {b with code := #[], size := 0} 1

structure Ticket where
  index : Nat
  plan : Plan

def Covered (args : List String) (a b : Image) (t : Ticket) : Prop :=
  a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧
  (∀ j : Fin a.bodies.size, j.val ≠ t.index → a.bodies[j.val]? = b.bodies[j.val]?) ∧
  ∃ x y, a.bodies[t.index]? = some x ∧ b.bodies[t.index]? = some y ∧
    sameFrame x y ∧ policy args a.pool x t.plan ∧
    decode x = some (t.plan.code false) ∧ decode y = some (t.plan.code true)

def certify (args : List String) (a b : Image) : Option {t : Ticket // Covered args a b t} := do
  let i := (a.bodies.zip b.bodies).findIdx (fun (x,y) => decide (x ≠ y))
  match hx : a.bodies[i]?, hy : b.bodies[i]? with
  | some x, some y =>
    let p ← hint x
    if h : a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧
        (∀ j : Fin a.bodies.size, j.val ≠ i → a.bodies[j.val]? = b.bodies[j.val]?) ∧
        sameFrame x y ∧ policy args a.pool x p ∧
        decode x = some (p.code false) ∧ decode y = some (p.code true) then
      return ⟨⟨i,p⟩,h.1,h.2.1,h.2.2.1,x,y,hx,hy,h.2.2.2⟩
    else none
  | _, _ => none

def verify (args : List String) (l r : IBF.Input) : Option Ticket :=
  match Site.read l, Site.read r with
  | .ok (some a), .ok (some b) => (certify args a b).map Subtype.val
  | _, _ => none

theorem images {args l r t} (ok : verify args l r = some t) :
    ∃ a b, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Covered args a b t := by
  unfold verify at ok
  split at ok
  · rename_i a b ha hb
    refine ⟨a,b,ha,hb,?_⟩
    cases cert : certify args a b with
    | none => simp [cert] at ok
    | some z =>
      simp [cert] at ok
      exact ok ▸ z.property
  · contradiction

theorem binary_sound {args l r t} (ok : verify args l r = some t) :
    ∃ a b x y u v, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Covered args a b t ∧ a.bodies[t.index]? = some x ∧ b.bodies[t.index]? = some y ∧
      decode x = some u ∧ decode y = some v ∧
      ∀ {W E : Type} (env : Env W E) w, Requires env t.plan w →
        Joined (run env u w) (run env v w) := by
  obtain ⟨a,b,ha,hb,h⟩ := images ok
  obtain ⟨x,y,hx,hy,_,_,du,dv⟩ := h.2.2.2
  exact ⟨a,b,x,y,_,_,ha,hb,h,hx,hy,du,dv,fun env w ready => composed env t.plan w ready⟩

end Branches
