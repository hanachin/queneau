import GuardIBF

/-! Infer a sufficient postcondition on one successful call. Clients
    must separately check its dispatch, arguments and declared contract. -/
namespace Contracts
open Flow Flow.Machine Flow.Facts Flow.GuardFlow
open GuardIBF (depth work)

inductive Return where
  | nonNil | nonFalse | truthy
  deriving DecidableEq

def Return.info : Return → Info
  | .nonNil => {nonNil := true}
  | .nonFalse => {nonFalse := true}
  | .truthy => ⟨true,true,false⟩

-- Which declared guarantees imply this obligation? The converse need
-- not hold: a Boolean excludes nil, while a nullable String excludes false.
def Return.covers (given needed : Return) : Bool :=
  decide (given = needed ∨ given = .truthy)

theorem covers_iff (given needed : Return) :
    given.covers needed ↔ ∀ v, given.info.ok v → needed.info.ok v := by
  constructor
  · intro ok v h
    simp only [Return.covers,decide_eq_true_eq] at ok
    rcases ok with rfl | rfl
    · exact h
    cases needed <;> simp_all [Return.info,Info.ok]
  · intro h
    have n := h .nil
    have f := h (.bool false)
    cases given <;> cases needed <;> simp_all [Return.covers,Return.info,Info.ok]

structure Need where
  pc : Nat
  label : Label
  result : Return

variable {H : Type} {p : Pool} {g h : Graph} {pc dst d : Nat} {l : Label} {c : Need}

-- Only the common, single-successor prefix before the selected site.
inductive Reached (p : Pool) (g : Graph) (rt : Runtime H) (start : State H) :
    Nat → State H → Prop where
  | entry : Reached p g rt start 0 start
  | next {i j op s t} : Reached p g rt start i s →
      g.lookup i = some ⟨op,[j]⟩ → (step p rt op s).2 = .take 0 t →
      Reached p g rt start j t

-- The premise constrains only the top value on success, never the
-- incoming receiver, effect on locals/world, or possibility of raising.
def Requires (p : Pool) (g : Graph) (c : Need) (rt : Runtime H) (start : State H) :=
  ∀ s t, Reached p g rt start c.pc s → (step p rt c.label s).2 = .take 0 t →
    ∃ v rest, t.stack = v :: rest ∧ c.result.info.ok v

def Site (g h : Graph) (c : Need) : Prop :=
  hasCall c.label ∧ ∃ j, g.lookup c.pc = some ⟨c.label,[j]⟩ ∧
    h.lookup c.pc = some ⟨c.label,[j]⟩

def Same (p : Pool) (g h : Graph) (pc d : Nat) (c : Need) : Prop :=
  ∀ {H : Type} (rt : Runtime H), Allocations p rt → ∀ start, Requires p g c rt start →
    ∀ s, Reached p g rt start pc s → ∀ n, 2*depth + d < n →
      project (Flow.run g (step p rt) n (some pc) s) =
      project (Flow.run h (step p rt) n (some pc) s)

private theorem prepend (left : g.lookup pc = some ⟨l,[dst]⟩)
    (right : h.lookup pc = some ⟨l,[dst]⟩)
    (tail : ∀ {H : Type} (rt : Runtime H), Allocations p rt → ∀ start, Requires p g c rt start →
      ∀ s t, Reached p g rt start pc s → (step p rt l s).2 = .take 0 t →
      ∀ n, 2*depth + d < n →
        project (Flow.run g (step p rt) n (some dst) t) =
        project (Flow.run h (step p rt) n (some dst) t)) :
    Same p g h pc (d+1) c := by
  intro H rt alloc start req s reached n enough
  cases n with
  | zero => omega
  | succ n =>
    conv => lhs; rw [Flow.run, left]
    conv => rhs; rw [Flow.run, right]
    cases go : step p rt l s with
    | mk event move =>
      simp only [go]
      cases move with
      | stop => rfl
      | take k t =>
        cases k with
        | succ k => cases n <;> rfl
        | zero =>
          have eq := tail rt alloc start req s t reached (congrArg Prod.snd go) n (by omega)
          simp only [List.getElem?_cons_zero,project,eq]

def post (r : Return) : Env := {stack := [⟨r.info,none⟩]}

private theorem atCall (r : Return) (left : g.lookup pc = some ⟨l,[dst]⟩)
    (right : h.lookup pc = some ⟨l,[dst]⟩)
    (tail : Valid p g h depth (post r) dst dst) :
    Same p g h pc (d+1) ⟨pc,l,r⟩ := by
  apply prepend left right
  intro H rt alloc start req s t reached stepOk n enough
  obtain ⟨v,vs,top,ok⟩ := req s t reached stepOk
  have holds : Holds (post r) t := by
    refine ⟨?_, (Facts.empty t).2, by simp [post], (Facts.empty t).aliases⟩
    simp [post,top,Fits,ok]
  exact tail rt alloc t holds n n (by omega) (by omega)

abbrev Answer (p : Pool) (g h : Graph) (pc d : Nat) :=
  {c : Need // Site g h c ∧ Same p g h pc d c}

-- Try a single exclusion before their conjunction. Failure to prove one
-- alternative says nothing about its necessity or about reachable values.
private def trySite (p : Pool) (g h : Graph) (pc dst d : Nat) (l : Label)
    (left : g.lookup pc = some ⟨l,[dst]⟩) (right : h.lookup pc = some ⟨l,[dst]⟩) :
    Option (Answer p g h pc (d+1)) := do
  if call : hasCall l then
    for r in [Return.nonNil,.nonFalse,.truthy] do
      if let some checked := walk p g h depth work (post r) dst dst then
        return ⟨⟨pc,l,r⟩, ⟨call,dst,left,right⟩, atCall r left right checked.property⟩
  none

def search (p : Pool) (g h : Graph) (pc : Nat) :
    (d : Nat) → Option (Answer p g h pc d)
  | 0 => none
  | d+1 => do
    match left : g.lookup pc with
    | some ⟨l,[dst]⟩ =>
      if right : h.lookup pc = some ⟨l,[dst]⟩ then
        if let some answer := trySite p g h pc dst d l left right then return answer
        let ⟨need, site, tail⟩ ← search p g h dst d
        return ⟨need, site, by
          apply prepend left right
          intro H rt alloc start req s t reach stepOk
          exact tail rt alloc start req t (.next reach left stepOk)⟩
      else none
    | _ => none

-- The search result carries a proof for a
-- particular binary pair, record, PC and label, not a global method rule.
def limit := 32

structure Report where
  index : Nat
  need : Need

def EvidenceWith (graph : IBF.Body → Option Graph) (a b : IBF.Raw) (r : Report) : Prop :=
  a.literals = b.literals ∧ ∃ x y xs ys g h,
    a.records[r.index]? = some x ∧ b.records[r.index]? = some y ∧
    x ≠ y ∧ a.records.set r.index y = b.records ∧
    GuardIBF.frames x.frame y.frame ∧ Images.supported x ∧ Images.supported y ∧
    Linear.Program x xs ∧ Linear.Program y ys ∧
    graph x = some g ∧ graph y = some h ∧ Site g h r.need ∧
    ∀ {H : Type} (rt : Runtime H), Allocations a.literals rt → ∀ s,
      Requires a.literals g r.need rt s → ∀ n, 2*depth + limit < n →
        effects (Linear.execute xs (step a.literals rt) n (some 0) s) =
        effects (Linear.execute ys (step b.literals rt) n (some 0) s)

private def get (records : List IBF.Body) (idx : Nat) :
    Option {x : IBF.Body // records[idx]? = some x} :=
  match records[idx]? with
  | some x => some ⟨x,rfl⟩
  | _ => none

-- Select the graph builder explicitly. Only clients that also check
-- the retained child may opt into a graph containing a literal send.
private def proveWith (graph : IBF.Body → Option Graph)
    (sound : ∀ {b g}, graph b = some g → Linear.blockGraph b = some g)
    (a b : IBF.Raw) (idx : Nat) :
    Option {r : Report // EvidenceWith graph a b r} := do
  let ⟨x,left⟩ ← get a.records idx
  let ⟨y,right⟩ ← get b.records idx
  if same : a.literals = b.literals ∧ x ≠ y ∧ a.records.set idx y = b.records ∧
      GuardIBF.frames x.frame y.frame ∧ Images.supported x ∧ Images.supported y then
    match hx : graph x, hy : graph y with
    | some g, some h =>
      if valid : wellFormed g ∧ wellFormed h then
        let ⟨c,site,ok⟩ ← search a.literals g h 0 limit
        return ⟨⟨idx,c⟩, by
          obtain ⟨pool,diff,others,frame,sx,sy⟩ := same
          obtain ⟨xs,px,lx⟩ := Linear.block_program (sound hx) (shape.mp valid.1)
          obtain ⟨ys,py,ly⟩ := Linear.block_program (sound hy) (shape.mp valid.2)
          refine ⟨pool,x,y,xs,ys,g,h,?_,?_,diff,others,frame,sx,sy,px,py,hx,hy,site,?_⟩
          · exact left
          · exact right
          intro H rt alloc s req n plenty
          rw [← pool, Linear.simulation lx, Linear.simulation ly]
          simpa only [effects_project] using
            congrArg effects (ok rt alloc s req s .entry n plenty)⟩
      else none
    | _, _ => none
  else none

abbrev Evidence := EvidenceWith Linear.graph

def provePair (a b : IBF.Raw) (idx : Nat) : Option {r : Report // Evidence a b r} :=
  proveWith Linear.graph Linear.extended a b idx

def proveScoped (a b : IBF.Raw) (idx : Nat) :
    Option {r : Report // EvidenceWith Linear.blockGraph a b r} :=
  proveWith Linear.blockGraph (fun h => h) a b idx

private def read (x : IBF.Input) : Option {a : IBF.Raw // IBF.decode x = .ok a} :=
  match IBF.decode x with
  | .ok a => some ⟨a,rfl⟩
  | .error _ => none

def Verified (x y : IBF.Input) (r : Report) : Prop :=
  ∃ a b, IBF.decode x = .ok a ∧ IBF.decode y = .ok b ∧ Evidence a b r

private def check (x y : IBF.Input) : Option {r : Report // Verified x y r} := do
  let ⟨a,ha⟩ ← read x
  let ⟨b,hb⟩ ← read y
  guard (a.literals = b.literals && a.records.length == b.records.length)
  let idx := (a.records.zip b.records).findIdx (fun (u,v) => decide (u ≠ v))
  let ⟨r,proof⟩ ← provePair a b idx
  return ⟨r,a,b,ha,hb,proof⟩

def diagnose (x y : IBF.Input) : Option Report := (check x y).map Subtype.val

theorem conditional {x y : IBF.Input} {r : Report} (ok : diagnose x y = some r) :
    Verified x y r := by
  obtain ⟨found,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact found.property

end Contracts
