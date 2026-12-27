import BodyProtocols

/-! Make global reads use a common, state-dependent address table.
    The table is free to change between calls. The supplied getter
    can observe the current frame, write state or raise. A write is
    still an ordinary instruction of the unchanged host. -/
namespace Site.Exec.Stack.Shared
open Flow Flow.Machine
variable {H : Type} {a b : Image} {args : List String} {m i : Nat} {p : Pool}

structure Access (H : Type) where
  resolve : State H → IBF.Literal → Nat
  read : Nat → State H → Aliases.Reply H

def address (args : List String) (d : Access H) (s : State H) (name : IBF.Literal) :=
  d.resolve s (NamePairs.key (Globals.pairs args) name)

def runtime (args : List String) (d : Access H) (base : Runtime H) : Runtime H :=
  {base with primitive := fun p l s =>
    match l with
    | ⟨"getglobal",_,[.word idx]⟩ =>
      match p[idx]? with
      | none => .error .invalid
      | some name => d.read (address args d s name) s
    | _ => base.primitive p l s}

def protocol (args : List String) (p : Pool) (d : Access H) (base : Runtime H) :
    Aliases.Globals args p (runtime args d base) where
  address := address args d
  read := d.read
  shared s x y mem := congrArg (d.resolve s) (NamePairs.respects _ x y mem)
  access id name e s lookup := by simp [runtime,word,lookup]

def builtin (l : Label) := l.opcode == "getglobal" || l.opcode == "leave"

def install (args : List String) (d : Nat → Access H) (base : Host H) : Host H :=
  {base with
    vm := fun i => runtime args (d i) (base.vm i)
    router := {base.router with selected := fun p i l => !builtin l && base.router.selected p i l}}

def supported : Part → Bool
  | .same | .endPC | .terminal _ => true
  | t => Uniform.globalRead t

def covers (a : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun i => (maps i).all fun t => supported t.part

theorem conditions {d : Nat → Access H} {base : Host H} {initial : Process H}
    (linked : LinkedImage m args a b (plans m args a b))
    (covered : covers a (plans m args a b)) :
    Conditions args a (plans m args a b) (install args d base) initial := by
  intro _ i _ _ s log _ t mem _
  have bound := Uniform.bound linked mem
  have ok := List.all_eq_true.mp (List.all_eq_true.mp covered i (List.mem_range.mpr bound)) t mem
  have allow : ∀ l, builtin l → (install args d base).router.allow a.pool i l := by
    intro l h
    simp [install,Router.allow,h]
  have valid := (linked.bodies i).permits mem
  obtain ⟨x,y,part⟩ := t
  cases part with
  | same | endPC => exact ⟨trivial,rfl⟩
  | terminal e => exact ⟨trivial,allow (plain "leave" e) rfl⟩
  | guard | identity | observed | skip | read => contradiction
  | law _ rule _ _ =>
    cases rule with
    | aliasRead target back =>
      cases target with
      | hashKey | method => contradiction
      | globalRead q =>
        refine ⟨Aliases.global (protocol args a.pool (d i) (base.vm i)) (q := q) valid.2.1 s log,?_⟩
        simp [localOnly,core,Rule.old,Rule.new,Alias.inputs,Alias.label]
        exact ⟨allow (q.label back) rfl,allow (q.label (!back)) rfl⟩
    | _ => contradiction

theorem binary {x y : IBF.Input} {count : Nat} (ok : verify m args x y = .ok (some count)) :
    ∃ a b, Site.readFor args x = .ok (some a) ∧ Site.readFor args y = .ok (some b) ∧
      (covers a (plans m args a b) →
      ∀ {H : Type} (d : Nat → Access H) (base : Host H) (i pc pc' : Nat) (s : State H),
        ((pc = 0 ∧ pc' = 0) ∨ (pc,pc') ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b (install args d base) (start i pc s) (start i pc' s)) := by
  obtain ⟨a,b,l,r,linked,result⟩ := Stack.binary ok
  exact ⟨a,b,l,r,fun covered {_} d base i pc pc' s entry =>
    result (install args d base) i pc pc' s entry (conditions linked covered)⟩

end Site.Exec.Stack.Shared
