import ReturnLaw
import SiteSignatures

/-! A condition is local to the retained instruction. MRI counts keyword
    values in argc. A literal block is a separate child reference. -/
namespace Flow.Scoped
open Machine

structure Call where
  method : String
  flags : Nat
  argc : Nat
  keywords? : Option (List String) := none
  block? : Option Nat := none
  deriving DecidableEq

namespace Call

def keys (c : Call) := c.keywords?.getD []

def key (c : Call) :=
  if c.keys.isEmpty then ReturnLaw.key c.method c.argc (if c.block?.isSome then 1 else 0)
  else
    let sig : _root_.Site.Identity.Signature :=
      ⟨none,c.method,c.argc - c.keys.length,c.keys,c.block?.isSome,[]⟩
    sig.name

def checkedKeys (p : Pool) (flags argc : Nat) (ids : List Nat) (block : Option Nat) :
    Option (Option (List String)) := do
  if ids.isEmpty then
    guard (ReturnLaw.simple flags argc (if block.isSome then 1 else 0))
    return none
  guard (flags == 36 && ids.length ≤ argc && argc < Contracts.limit)
  let keys ← ids.mapM (_root_.Site.sym p)
  guard (keys.length ≤ argc && keys.all _root_.Site.Identity.component && decide keys.Nodup)
  return some keys

def label (c : Call) (event id : Nat) (ids : List Nat) : Label :=
  let op : Operand := .call (id+1) c.flags c.argc ids
  match c.block? with
  | none => ⟨"opt_send_without_block",event,[op]⟩
  | some child => ⟨"send",event,[op,.word (child+1)]⟩

def identify (p : Pool) (id flags argc : Nat) (ids : List Nat) (block : Option Nat) : Option Call := do
  let name ← ReturnLaw.method p id
  let keys ← checkedKeys p flags argc ids block
  return ⟨name,flags,argc,keys,block⟩

def read (p : Pool) : Label → Option Call
  | ⟨"opt_send_without_block",_,[.call (id+1) flags argc ids]⟩ =>
    identify p id flags argc ids none
  | ⟨"send",_,[.call (id+1) flags argc ids,.word (child+1)]⟩ =>
    identify p id flags argc ids (some child)
  | _ => none

theorem identified {p id flags argc ids block c}
    (ok : identify p id flags argc ids block = some c) :
    c.flags = flags ∧ c.argc = argc ∧ c.block? = block ∧
      ReturnLaw.method p id = some c.method ∧ ids.mapM (_root_.Site.sym p) = some c.keys ∧
      c.keys.Nodup ∧ c.keys.length ≤ c.argc := by
  simp [identify,Option.bind_eq_some_iff] at ok
  obtain ⟨name,mid,x,valid,rfl⟩ := ok
  refine ⟨rfl,rfl,rfl,mid,?_⟩
  cases ids with
  | nil =>
    simp [checkedKeys,guard,Option.bind_eq_some_iff] at valid
    simp [keys,← valid.2]
  | cons i rest =>
    simp [checkedKeys,guard,Option.bind_eq_some_iff] at valid
    obtain ⟨_,labels,found,⟨size,_,unique⟩,rfl⟩ := valid
    exact ⟨by simpa [keys,Option.bind_eq_some_iff] using found,unique,size⟩

theorem exact {p l c} (ok : read p l = some c) :
    ∃ event id ids, l = c.label event id ids ∧
      ReturnLaw.method p id = some c.method ∧ ids.mapM (_root_.Site.sym p) = some c.keys ∧
      c.keys.Nodup ∧ c.keys.length ≤ c.argc := by
  unfold read at ok
  split at ok <;> try contradiction
  · rename_i event id flags argc ids
    obtain ⟨hf,hn,hb,rest⟩ := identified ok
    exact ⟨event,id,ids,by simp [label,hf,hn,hb],rest⟩
  · rename_i event id flags argc ids child
    obtain ⟨hf,hn,hb,rest⟩ := identified ok
    exact ⟨event,id,ids,by simp [label,hf,hn,hb],rest⟩

-- A block is carried by the identical retained send, never inferred from
-- a return signature. Check the actual child on both sides of the batch.
-- Keep the first fragment free of captures, argument binding, nested
-- blocks and non-local exits. We place no bound on how often it is used.
def Child (a b : IBF.Raw) (index child : Nat) (body : IBF.Body) : Prop :=
  index < child ∧ a.records[child]? = some body ∧ b.records[child]? = some body ∧
  body.frame.metadata[0]? = some 2 ∧ body.frame.metadata[1]? = some 0 ∧
  body.frame.metadata[2]? = some 0 ∧ body.frame.metadata[11]? = some (index+1) ∧
  body.frame.captures.isEmpty = true ∧ body.frame.locals.isEmpty = true ∧
  Images.supported body = true ∧ (Linear.graph body).isSome = true

instance (a b : IBF.Raw) (index child : Nat) (body : IBF.Body) :
    Decidable (Child a b index child body) := by
  unfold Child
  infer_instance

def Linked (a b : IBF.Raw) (index : Nat) (c : Call) : Prop :=
  ∀ child, c.block? = some child → 0 < c.argc ∧ ∃ body, Child a b index child body

def link (a b : IBF.Raw) (index : Nat) (c : Call) : Option (PLift (Linked a b index c)) := do
  match h : c.block? with
  | none => return ⟨fun _ ok => by rw [h] at ok; contradiction⟩
  | some child =>
    let body ← a.records[child]?
    if ok : 0 < c.argc ∧ Child a b index child body then
      return ⟨fun j here => by
        have eq := Option.some.inj (here.symm.trans h)
        cases eq
        exact ⟨ok.1,body,ok.2⟩⟩
    none

end Call
end Flow.Scoped
