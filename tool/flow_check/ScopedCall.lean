import ReturnLaw
import SiteSignatures

/-! A condition is local to the retained instruction. A keyword consumes
    one value in MRI's argc, but is not an extra positional argument. -/
namespace Flow.Scoped
open Machine

structure Call where
  method : String
  flags : Nat
  argc : Nat
  keywords? : Option (List String) := none
  deriving DecidableEq

namespace Call

def keys (c : Call) := c.keywords?.getD []

def key (c : Call) :=
  if c.keys.isEmpty then ReturnLaw.key c.method c.argc 0
  else
    let sig : _root_.Site.Identity.Signature :=
      ⟨none,c.method,c.argc - c.keys.length,c.keys,false,[]⟩
    sig.name

def checkedKeys (p : Pool) (flags argc : Nat) (ids : List Nat) : Option (Option (List String)) := do
  if ids.isEmpty then
    guard (ReturnLaw.simple flags argc 0)
    return none
  guard (flags == 36 && ids.length ≤ argc && argc < Contracts.limit)
  let keys ← ids.mapM (_root_.Site.sym p)
  guard (keys.length ≤ argc && keys.all _root_.Site.Identity.component && decide keys.Nodup)
  return some keys

def read (p : Pool) (l : Label) : Option Call := do
  let ⟨"opt_send_without_block",_,[.call (id+1) flags argc ids]⟩ := l | none
  let name ← ReturnLaw.method p id
  let keys ← checkedKeys p flags argc ids
  return ⟨name,flags,argc,keys⟩

theorem exact {p l c} (ok : read p l = some c) :
    ∃ event id ids, l = ⟨"opt_send_without_block",event,[.call (id+1) c.flags c.argc ids]⟩ ∧
      ReturnLaw.method p id = some c.method ∧ ids.mapM (_root_.Site.sym p) = some c.keys ∧
      c.keys.Nodup ∧ c.keys.length ≤ c.argc := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i event id flags argc ids
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨name,mid,x,valid,rfl⟩ := ok
  refine ⟨event,id,ids,rfl,mid,?_⟩
  cases ids with
  | nil =>
    simp [checkedKeys,guard,Option.bind_eq_some_iff] at valid
    simp [keys,← valid.2]
  | cons i rest =>
    simp [checkedKeys,guard,Option.bind_eq_some_iff] at valid
    obtain ⟨_,labels,found,⟨size,_,unique⟩,rfl⟩ := valid
    exact ⟨by simpa [keys,Option.bind_eq_some_iff] using found,unique,size⟩

end Call
end Flow.Scoped
