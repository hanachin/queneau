import experiments.Nested
import experiments.HandlerIBF

/-! Recognize the block and its parent as a unit. The transfer opcode
    alone does not determine the target. Check the call, its break
    catch, the block's next/redo rows and the child-to-parent links. -/
namespace Nested
open Site Handlers
open Flow (Label)

def Action.name : Action → String
  | .value => "value"
  | .ret => "return"
  | .brk => "break"
  | .nxt => "next"

def Action.ops : Action → Array Label
  | .value => #[]
  | .ret => #[word "throw" 1]
  | .brk => #[word "throw" 2]
  | .nxt => #[word "throw" 32771] -- VM_THROW_NO_ESCAPE_FLAG | TAG_NEXT

def actionAt (op : Label) (normal : String) : Option Action :=
  if op = plain normal then some .value
  else [Action.ret,.brk,.nxt].find? fun a => decide (a.ops = #[op])

def inlineCleanup (mid : Nat) (a : Action) :=
  #[plain "putself",invoke mid] ++ a.ops ++ #[plain "pop"]

def cleanupInfo (a : Image) (i fid : Nat) : Option (Ensure × Action) := do
  let ops := labels (← child a i fid 5)
  let mid ← callId a.pool (← ops[1]?)
  let onCleanup ← actionAt (← ops[2]?) "pop"
  guard (ops = inlineCleanup mid onCleanup ++ rethrow)
  return (⟨fid,mid⟩,onCleanup)

def layer (a : Image) (i id fid : Nat) : Option Layer := do
  let rescueOps := labels (← child a i id 4)
  let action ← actionAt (← rescueOps[6]?) "leave"
  let handler ← rescueWith a i id action.ops (if action = .value then 13 else 15)
  let (f,onCleanup) ← cleanupInfo a i fid
  return ⟨handler,action,f,onCleanup⟩

def scanLayers {α : Type} (read : Image → Nat → Nat → Nat → Option α)
    (a : Image) (i : Nat) (raw : Array Nat) : Option (List α) := do
  guard (raw.size ≥ 30 && (raw.size-12)%18 == 0)
  let mut out := #[]
  for k in [:(raw.size-12)/18] do
    out := out.push (← read a i (← raw[18*k]?) (← raw[18*k+12]?))
  return out.toList

def epilogue (ls : List Layer) : Array Label :=
  ls.toArray.flatMap (fun l => #[plain "nop"] ++ inlineCleanup l.cleanup.mid l.onCleanup) ++ #[plain "leave" 512]

def caller (a : Image) (i : Nat) (b : Body) : Option (String × Nat) := do
  let some (p+1) := b.frame.metadata[11]? | none
  let method ← a.bodies[p]?
  guard (method.frame.metadata[0]? == some 1 && method.frame.optional.isEmpty &&
    method.frame.locals.size == 1 && method.frame.handlers == #[i+1,9,0,4,4,0])
  let ops := labels method
  let [.call (visit+1) ..,.word _] := (← ops[1]?).operands | none
  let finish ← callId a.pool (← ops[5]?)
  let name ← sym a.pool visit
  guard (ops = #[plain "putself" 8, ⟨"send",0,[.call (visit+1) 4 0 [],.word (i+1)]⟩,
    word "setlocal_WC_0" 3,plain "putself",word "getlocal_WC_0" 3,
    ⟨"send",0,[.call (finish+1) 20 1 [],.word 0]⟩,Branches.leave])
  return (name,finish)

def decode (a : Image) (i : Nat) : Option Program := do
  let b ← a.bodies[i]?
  guard (b.frame.optional.isEmpty && b.frame.metadata.extract 0 4 == #[2,1,2,2])
  let (visit,finish) ← caller a i b
  let ls ← scanLayers layer a i b.frame.handlers
  let base := origin ls
  if base == 1 then guard ((labels b)[0]? = some (plain "nop" 256))
  let (body,stop) ← window b 256 (epilogue ls) base
  guard (b.frame.handlers == table ls stop)
  return ⟨body,⟨ls,visit,finish⟩,stop⟩

-- The call opcode alone cannot tell whether a block is yielded to,
-- captured as a lambda, invoked repeatedly, or allowed to escape.
def spec : Pair.Spec Scope where
  readBody := decode
  raw := fun s => table s.layers
  allow := fun args s => args.contains ("single-yield:" ++ s.visit)
abbrev Ticket := Pair.Ticket Scope
abbrev verify := Pair.verify spec

theorem named_call {args l r t} (ok : verify args l r = some t) :
    ("single-yield:" ++ t.shape.visit) ∈ args := by
  obtain ⟨_,_,_,_,h⟩ := Pair.images spec ok
  obtain ⟨_,_,_,_,_,_,allow,_⟩ := h.2.2.2
  simpa [spec] using allow

theorem binary_sound {args l r t} (ok : verify args l r = some t) :
    ∃ a b u v, Site.read l = .ok (some a) ∧ Site.read r = .ok (some b) ∧
      Pair.Covered spec args a b t ∧ decode a t.index = some u ∧ decode b t.index = some v ∧
      0 < u.stop ∧ 0 < v.stop ∧
      ∀ {W E : Type} (c : Runtime W E) (env : Branches.Env W E) w, Branches.Requires env t.plan w →
        ∀ i j, 0 < i → i ≤ u.stop → 0 < j → j ≤ v.stop →
          ∃ o, run c env u i w = some o ∧ run c env v j w = some o := by
  obtain ⟨a,b,ha,hb,h⟩ := Pair.images spec ok
  obtain ⟨_,_,_,_,_,_,_,⟨nl,_,du⟩,⟨nr,_,dv⟩⟩ := h.2.2.2
  exact ⟨a,b,_,_,ha,hb,h,du,dv,nl,nr,fun c env w ready _ _ li hi lj hj =>
    composed c env t.plan t.shape w ready li hi lj hj⟩

end Nested
