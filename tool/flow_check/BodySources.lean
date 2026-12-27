import BodyOrigins

/-! Reduce numeric site conditions to properties of actual sources.
    No assumptions about the result or stack of a containing method.
    In particular a prior assignment or unrelated send cannot be used
    as a witness for a later receiver just because its name matches. -/
namespace Site.Exec.Stack.Source
open Flow Flow.Machine Origin

variable {H : Type} {a : Image} {host : Host H} {initial : Process H}
  {i pc : Nat} {s : State H} {l : Label} {domain : Nat → Prop}

-- Reference numbers (for example floats) are supplied by the host.
-- nil and Boolean values cannot be declared numeric, even by the host.
def IsNumber (domain : Nat → Prop) : Value → Prop
  | .integer _ => True
  | .ref id => domain id
  | _ => False

def Top (domain : Nat → Prop) (s : State H) :=
  ∃ v rest, s.stack = v :: rest ∧ IsNumber domain v

def Slot (domain : Nat → Prop) (s : State H) (n : Nat) :=
  ∃ v, s.locals[n]? = some v ∧ IsNumber domain v

-- Require a number only on successful production. A call can mutate
-- the world, raise, or fail to return. A caller never supplies a
-- numeric-site result, a Boolean value, or an execution equivalence.
def Produces (a : Image) (host : Host H) (initial : Process H) (i pc : Nat)
    (domain : Nat → Prop) (l : Label) :=
  ∀ s, (fetch (atIndex a i) pc).map Op.label = some l → At a host initial i pc s →
    ∀ k t, (step a.pool (host.vm i) l s).2 = .take k t → Top domain t

def Standard (p : Pool) (vm : Runtime H) (domain : Nat → Prop) (rev : Bool) (test : Test) :=
  ∀ v, IsNumber domain v → ∀ base log, Nonempty (Number p vm test rev v base log)

theorem local_read {n event : Nat}
    (slot : ∀ s, (fetch (atIndex a i) pc).map Op.label = some (word "getlocal_WC_0" (n+3) event) →
      At a host initial i pc s → Slot domain s n) :
    Produces a host initial i pc domain (word "getlocal_WC_0" (n+3) event) := by
  intro s here reached k t go
  obtain ⟨v,h,typed⟩ := slot s here reached
  simp [step,Flow.Machine.advance,word,localSlot,h] at go
  obtain ⟨rfl,rfl⟩ := go
  exact ⟨v,_,rfl,typed⟩

theorem fixed_read {event : Nat} {name : String}
    (known : name = "putobject_INT2FIX_0_" ∨ name = "putobject_INT2FIX_1_") :
    Produces a host initial i pc domain (plain name event) := by
  intro s _ _ k t go
  rcases known with rfl | rfl <;> simp [step,Flow.Machine.advance,plain] at go <;>
    obtain ⟨rfl,rfl⟩ := go <;> exact ⟨_,_,rfl,trivial⟩

def Read (a : Image) (host : Host H) (initial : Process H) (i pc : Nat)
    (domain : Nat → Prop) (l : Label) : Prop :=
  match l with
  | ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ => ∀ s, At a host initial i pc s → Slot domain s n
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ | ⟨"putobject_INT2FIX_1_",_,[]⟩ => True
  | _ => Produces a host initial i pc domain l

theorem read {l : Label} (h : Read a host initial i pc domain l) :
    Produces a host initial i pc domain l := by
  unfold Read at h
  split at h
  · exact local_read (fun s _ reached => h s reached)
  · exact fixed_read (.inl rfl)
  · exact fixed_read (.inr rfl)
  · exact h

private theorem assigned {u v : State H} {e f n j k : Nat}
    (dup : (step a.pool (host.vm i) (plain "dup" e) s).2 = .take j u)
    (write : (step a.pool (host.vm i) (word "setlocal_WC_0" n f) u).2 = .take k v)
    (typed : Top domain s) : Top domain v := by
  obtain ⟨x,xs,stack,known⟩ := typed
  simp [step,Flow.Machine.advance,plain,stack] at dup
  obtain ⟨rfl,rfl⟩ := dup
  simp [step,Flow.Machine.advance,word,localSlot] at write
  split at write
  · contradiction
  split at write
  · contradiction
  simp at write
  obtain ⟨rfl,rfl⟩ := write
  exact ⟨x,xs,rfl,known⟩

-- Newest instruction first. A temporary assignment may duplicate
-- the receiver before writing it to a local.
def source : List Label → Option Label
  | [x] => some x
  | [⟨"setlocal_WC_0",_,[.word _]⟩,⟨"dup",_,[]⟩,x] => some x
  | _ => none

theorem produced {ls : List Label} (h : Past a host initial i ls pc s)
    (src : source ls = some l) (fact : Read a host initial i (ls.foldl previous pc) domain l) :
    Top domain s := by
  have fact := read fact
  unfold source at src
  split at src
  · cases src
    cases h with
    | step found reached go _ => exact fact _ found reached _ _ go
  · cases src
    cases h with
    | step _ _ write prev =>
      cases prev with
      | step _ _ dup earlier =>
        cases earlier with
        | step found reached go _ => exact assigned dup write (fact _ found reached _ _ go)
  · contradiction

private theorem numeric {p : Pool} {vm : Runtime H} {t : Test}
    (facts : Top domain s) (ordinary : Standard p vm domain false t) (log : History) :
    Numeric p vm t s log := by
  obtain ⟨v,xs,stack,known⟩ := facts
  exact ⟨v,{s with stack := xs},by cases s; simp_all [put],ordinary _ known _ _⟩

inductive Requirement where
  | none
  | number (atPC : Nat) (l : Label) (t : Test)
  | reversed (slot : Nat) (t : Test)
  | site

def infer (b : Body) (allow : Label → Bool) (pc : Nat) : Part → Requirement
  | .same | .endPC => .none
  | .law _ (.number load t) _ _ =>
    let labels := load.toList.reverse
    match source labels with
    | some l => if preceding b allow labels pc then .number (labels.foldl previous pc) l t else .site
    | none => .site
  | .law _ (.reversed ⟨"getlocal_WC_0",0,[.word (n+3)]⟩ _ t) _ _ => .reversed n t
  | _ => .site

def Requires (args : List String) (a : Image) (host : Host H) (initial : Process H)
    (i pc : Nat) (part : Part) (domain : Nat → Prop) : Requirement → Prop
  | .none => True
  | .number x l t => Read a host initial i x domain l ∧ Standard a.pool (host.vm i) domain false t
  | .reversed n t =>
    (∀ s, At a host initial i pc s → Slot domain s n) ∧ Standard a.pool (host.vm i) domain true t
  | .site => ∀ s, At a host initial i pc s → ∀ log, Need args a.pool (host.vm i) s log part

theorem infer_sound {part : Part} {args : List String} (startOK : Started a initial)
    (input : At a host initial i pc s)
    (given : Requires args a host initial i pc part domain
      (infer (atIndex a i) (host.router.allow a.pool i) pc part)) (log : History) :
    Need args a.pool (host.vm i) s log part := by
  unfold infer at given
  split at given
  · trivial
  · trivial
  · dsimp only at given
    split at given
    · rename_i l hs
      split at given
      · rename_i good
        exact numeric (produced (past startOK input good) hs given.1) given.2 log
      · exact given s input log
    · exact given s input log
  · obtain ⟨v,read,typed⟩ := given.1 s input
    exact ⟨_,v,rfl,read,given.2 v typed s log⟩
  · exact given s input log

-- Other families still have their explicit site obligations. This
-- theorem also applies to mixed files and to frames entered recursively.
def Inputs (args : List String) (a : Image) (maps : Maps) (host : Host H)
    (initial : Process H) (domain : Nat → Prop) :=
  ∀ i, ∀ point ∈ maps i,
    let allow := host.router.allow a.pool i
    localOnly allow point.part ∧ Requires args a host initial i point.x point.part domain
      (infer (atIndex a i) allow point.x point.part)

theorem conditions {maps : Maps} {args : List String} (startOK : Started a initial)
    (facts : Inputs args a maps host initial domain) :
    Conditions args a maps host initial := by
  intro n i rest pc s log reached t mem eq
  subst pc
  obtain ⟨guarded,input⟩ := facts i t mem
  exact ⟨infer_sound startOK ⟨n,rest,log,reached⟩ input log,guarded⟩

theorem binary {left right : IBF.Input} {m count : Nat} {args : List String}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H) (domain : Nat → Prop),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a (plans m args a b) host (start i x s) domain →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,_,proof⟩ := Stack.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro H host i x y s domain entrance facts
  apply proof host i x y s entrance
  apply conditions _ facts
  refine ⟨i,x,s,rfl,?_⟩
  rcases entrance with ⟨rfl,rfl⟩ | mem
  · simp [entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

end Site.Exec.Stack.Source
