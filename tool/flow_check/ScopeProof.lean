import FormalArguments
import ClosedGuards

/-!
A sufficient condition for each changed method. The request and its
proof are constructed together from the two binary inputs. An answer
only supplies a postcondition for a retained call at that position.
-/
namespace Flow.Scoped
open Machine Contracts

structure Address extends Call where
  record : Nat
  pc : Nat
  route : List Nat
  rootBefore : Nat
  rootAfter : Nat
  nodeBefore : Nat
  nodeAfter : Nat
  forwarded? : Option Forward.Binding := none
  deriving DecidableEq

structure Question where
  atCall : Address
  required : Return
  deriving DecidableEq

structure Answer where
  atCall : Address
  given : Return
  deriving DecidableEq

-- The IBF reader has already checked widths, count and minimal encodings.
-- MRI starts from zero and stores signed deltas, one per instruction.
def nodeAt (raw : IBF.Raw) (index pc : Nat) : Option Nat := do
  let body ← raw.records[index]?
  let nodes ← raw.nodes[index]?
  let starts := Linear.starts 0 (← Linear.decode body)
  let target := starts.findIdx (· == pc)
  guard (target < starts.length)
  let mut ordinal := 0
  let mut shift := 0
  let mut delta := 0
  let mut value : Int := 0
  for byte in nodes.deltas.data do
    delta := delta + ((byte.toNat % 128) <<< shift)
    if byte < 128 then
      value := value + (if delta % 2 == 0 then ((delta/2 : Nat) : Int) else -((delta/2 : Nat) : Int) - 1)
      if ordinal == target then
        guard (value > 0)
        return value.toNat
      shift := 0
      delta := 0
      ordinal := ordinal+1
    else
      shift := shift+7
  none

-- The method entry and the actual word offsets on the common prefix.
inductive Route (g h : Graph) (goal : Nat) : Nat → List Nat → Prop where
  | stop : Route g h goal goal [goal]
  | next {pc j l rest} : g.lookup pc = some ⟨l,[j]⟩ → h.lookup pc = some ⟨l,[j]⟩ →
      Route g h goal j rest → Route g h goal pc (pc :: rest)

def traceTo (g h : Graph) (goal : Nat) :
    Nat → (pc : Nat) → Option {ps // Route g h goal pc ps}
  | 0, _ => none
  | fuel+1, pc => do
    if done : pc = goal then return ⟨[goal],done.symm ▸ Route.stop⟩
    match first : g.lookup pc with
    | some ⟨l,[j]⟩ =>
      if other : h.lookup pc = some ⟨l,[j]⟩ then
        let ⟨ps,tail⟩ ← traceTo g h goal fuel j
        return ⟨pc::ps,.next first other tail⟩
      else none
    | _ => none

-- The only send with a child in this method must be the selected site.
def sole (g : Graph) (pc : Nat) : Bool :=
  g.all fun row => row.2.label.opcode != "send" || row.1 == pc

def RouteAt (a b : IBF.Raw) (r : Report) (route : List Nat) :=
  ∃ g h, (a.records[r.index]?.bind Linear.blockGraph) = some g ∧
    (b.records[r.index]?.bind Linear.blockGraph) = some h ∧ sole g r.need.pc ∧ sole h r.need.pc ∧
    Route g h r.need.pc 0 route

def routeAt (a b : IBF.Raw) (r : Report) : Option {ps // RouteAt a b r ps} := do
  match hg : a.records[r.index]?.bind Linear.blockGraph, hh : b.records[r.index]?.bind Linear.blockGraph with
  | some g, some h =>
    let ⟨route,ok⟩ ← traceTo g h r.need.pc limit 0
    if unique : sole g r.need.pc ∧ sole h r.need.pc then
      return ⟨route,g,h,hg,hh,unique.1,unique.2,ok⟩
    none
  | _, _ => none

def question (a b : IBF.Raw) (r : Report) : Option Question := do
  let c ← Call.read a.literals r.need.label
  let _ ← Call.link a b r.index c
  let x ← nodeAt a r.index r.need.pc
  let y ← nodeAt b r.index r.need.pc
  let aRoot := (← a.nodes[r.index]?).root
  let bRoot := (← b.nodes[r.index]?).root
  let route ← routeAt a b r
  return ⟨⟨c,r.index,r.need.pc,route.val,aRoot,bRoot,x,y,
    Forward.binding a b r.index r.need.pc c⟩,r.need.result⟩

abbrev Row := (IBF.Body × IBF.Body) × Nat

def Pair (a b : IBF.Raw) (t : Row) (q : Question) : Prop :=
  ∃ r, r.index = t.2 ∧ EvidenceWith Linear.blockGraph a (ReturnLaw.isolated a t.2 t.1.2) r ∧ question a b r = some q

-- An unchanged record needs no evidence. Local proof search in a mixed
-- file is enabled only when the caller explicitly selected guards.
def Internal (guards : Bool) (a b : IBF.Raw) (t : Row) : Prop :=
  t.1.1 = t.1.2 ∨ guards = true ∧ ClosedGuards.Local a b t.2 t.1.1 t.1.2

def internalProof (guards : Bool) (a b : IBF.Raw) (t : Row) : Option (PLift (Internal guards a b t)) := do
  if same : t.1.1 = t.1.2 then return ⟨.inl same⟩
  if allowed : guards = true then
    let cert ← ClosedGuards.localProof a b t.2 t.1.1 t.1.2
    return ⟨.inr ⟨allowed,cert.down⟩⟩
  none

def Covers (guards : Bool) (a b : IBF.Raw) (rows : List Row) (qs : List Question) : Prop :=
  (∀ t ∈ rows, Internal guards a b t ∨ ∃ q ∈ qs, Pair a b t q) ∧
  (∀ q ∈ qs, ∃ t ∈ rows, Pair a b t q)

def gather (guards : Bool) (a b : IBF.Raw) : (rows : List Row) → Option {qs // Covers guards a b rows qs}
  | [] => some ⟨[],by simp [Covers]⟩
  | t :: rest => do
    if let some same := internalProof guards a b t then
      let ⟨qs,all,real⟩ ← gather guards a b rest
      return ⟨qs, by
        constructor
        · simpa only [List.forall_mem_cons] using And.intro
            (Or.inl same.down : Internal guards a b t ∨ ∃ q ∈ qs, Pair a b t q) all
        · intro q h
          obtain ⟨u,mem,proof⟩ := real q h
          exact ⟨u,List.mem_cons_of_mem _ mem,proof⟩⟩
    guard (!GuardIBF.guarded a.literals t.1.1 t.1.2)
    let ⟨r,ok⟩ ← proveScoped a (ReturnLaw.isolated a t.2 t.1.2) t.2
    if idx : r.index = t.2 then
      match h : question a b r with
      | some q =>
        let pair : Pair a b t q := ⟨r,idx,ok,h⟩
        let ⟨qs,all,real⟩ ← gather guards a b rest
        return ⟨q::qs,by
          constructor
          · intro u mem
            rcases List.mem_cons.mp mem with rfl | old
            · exact .inr ⟨_,List.mem_cons_self,pair⟩
            rcases all u old with eq | ⟨p,inside,proof⟩
            · exact .inl eq
            · exact .inr ⟨_,List.mem_cons_of_mem _ inside,proof⟩
          · intro p mem
            rcases List.mem_cons.mp mem with rfl | old
            · exact ⟨_,List.mem_cons_self,pair⟩
            obtain ⟨u,inside,proof⟩ := real p old
            exact ⟨_,List.mem_cons_of_mem _ inside,proof⟩⟩
      | none => none
    else none

-- The internal part of the receipt is derived from the actual images
-- and checked sites, never from a provider's report.
def unasked (rows : List Row) (qs : List Question) :=
  rows.filterMap fun t =>
    if t.1.1 ≠ t.1.2 ∧ ∀ q ∈ qs, q.atCall.record ≠ t.2 then some t.2 else none

def Complete (guards : Bool) (left right : IBF.Input) (qs : List Question) (internal : List Nat) :=
  ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
    a.literals = b.literals ∧ a.records.length = b.records.length ∧
    a.records ≠ b.records ∧ qs ≠ [] ∧
    internal = unasked (a.records.zip b.records).zipIdx qs ∧
    Covers guards a b (a.records.zip b.records).zipIdx qs

-- Unsupported programs have no requests. In particular we never issue
-- one answerable request for only a subset of the changed methods.
def prepare (guards : Bool) (left right : IBF.Input) :
    Option {plan : List Question × List Nat // Complete guards left right plan.1 plan.2} := do
  match ha : IBF.decode left, hb : IBF.decode right with
  | .ok a, .ok b =>
    if h : a.literals = b.literals ∧ a.records.length = b.records.length ∧ a.records ≠ b.records then
      let ⟨qs,covered⟩ ← gather guards a b (a.records.zip b.records).zipIdx
      if someQ : qs ≠ [] then
        let result := (qs,unasked (a.records.zip b.records).zipIdx qs)
        return ⟨result,a,b,ha,hb,h.1,h.2.1,h.2.2,someQ,rfl,covered⟩
      else none
    else none
  | _, _ => none

def diagnose (guards : Bool) (left right : IBF.Input) := (prepare guards left right).map Subtype.val

theorem complete {guards left right qs internal} (ok : diagnose guards left right = some (qs,internal)) :
    Complete guards left right qs internal := by
  obtain ⟨found,_,eq⟩ := Option.map_eq_some_iff.mp ok
  have proof := found.property
  rw [eq] at proof
  exact proof

def responds (qs : List Question) (answers : List Answer) : Bool :=
  qs.length == answers.length && (qs.zip answers).all fun (q,r) =>
    decide (q.atCall = r.atCall) && r.given.covers q.required

theorem answered {qs answers} (ok : responds qs answers) :
    ∀ q ∈ qs, ∃ r ∈ answers, q.atCall = r.atCall ∧ r.given.covers q.required := by
  induction qs generalizing answers with
  | nil => simp
  | cons q qs ih =>
    cases answers with
    | nil => simp [responds] at ok
    | cons r rs =>
      simp [responds] at ok
      obtain ⟨size,⟨addr,supply⟩,tail⟩ := ok
      intro p mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨r,List.mem_cons_self,addr,supply⟩
      obtain ⟨s,inside,proof⟩ := ih (answers := rs) (by simp [responds,size]; exact tail) p old
      exact ⟨s,List.mem_cons_of_mem _ inside,proof⟩

theorem requested {qs answers} (ok : responds qs answers) :
    ∀ r ∈ answers, ∃ q ∈ qs, q.atCall = r.atCall := by
  induction qs generalizing answers with
  | nil => cases answers <;> simp_all [responds]
  | cons q qs ih =>
    cases answers with
    | nil => simp
    | cons r rs =>
      simp [responds] at ok
      obtain ⟨size,⟨addr,_⟩,tail⟩ := ok
      intro a mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨q,List.mem_cons_self,addr⟩
      obtain ⟨s,inside,eq⟩ := ih (answers := rs) (by simp [responds,size]; exact tail) a old
      exact ⟨s,List.mem_cons_of_mem _ inside,eq⟩

-- Conditional on reaching this particular call in the original method.
-- An exception at that call has no obligation on a nonexistent return.
def AtReturn {H : Type} (p : Pool) (g : Graph) (rt : Runtime H)
    (s : State H) (r : Answer) (op : Label) : Prop :=
  ∀ before after, Reached p g rt s r.atCall.pc before →
    (step p rt op before).2 = .take 0 after →
    ∃ v rest, after.stack = v :: rest ∧ r.given.info.ok v

def Agreement (p : Pool) (x y : IBF.Body) (i : Nat) (answers : List Answer) :=
  GuardIBF.Agreement false p x y ∨ ∃ r ∈ answers, r.atCall.record = i ∧
    ∃ xs ys g h l j, Linear.Program x xs ∧ Linear.Program y ys ∧
      Linear.blockGraph x = some g ∧ Linear.blockGraph y = some h ∧
      g.lookup r.atCall.pc = some (Node.mk l [j]) ∧ h.lookup r.atCall.pc = some (Node.mk l [j]) ∧
      Call.read p l = some r.atCall.toCall ∧
      ∀ {H : Type} (rt : Runtime H), Facts.Allocations p rt → ∀ s,
        AtReturn p g rt s r l → ∀ n, 2*GuardIBF.depth + limit < n →
          GuardFlow.effects (Linear.execute xs (step p rt) n (some 0) s) =
          GuardFlow.effects (Linear.execute ys (step p rt) n (some 0) s)

theorem points {a b r q} (ok : question a b r = some q) :
    q.atCall.record = r.index ∧ q.atCall.pc = r.need.pc ∧ q.required = r.need.result ∧
    Call.read a.literals r.need.label = some q.atCall.toCall := by
  simp [question,Option.bind_eq_some_iff] at ok
  obtain ⟨_,mid,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,mid⟩

theorem location {a b r q} (ok : question a b r = some q) :
    RouteAt a b r q.atCall.route ∧
    nodeAt a r.index r.need.pc = some q.atCall.nodeBefore ∧
    nodeAt b r.index r.need.pc = some q.atCall.nodeAfter ∧
    ∃ event id ids, r.need.label = q.atCall.label event id ids ∧
      ReturnLaw.method a.literals id = some q.atCall.method ∧
      ids.mapM (_root_.Site.sym a.literals) = some q.atCall.keys ∧
      q.atCall.keys.Nodup ∧ q.atCall.keys.length ≤ q.atCall.argc := by
  simp [question,Option.bind_eq_some_iff] at ok
  obtain ⟨_,mid,_,x,hx,y,hy,_,_,_,_,route,rh,rfl⟩ := ok
  obtain ⟨steps,_,rfl⟩ := Option.map_eq_some_iff.mp (show (routeAt a b r).map Subtype.val = some route from rh)
  exact ⟨steps.property,hx,hy,Call.exact mid⟩

theorem linked {a b r q} (ok : question a b r = some q) :
    Call.Linked a b q.atCall.record q.atCall.toCall := by
  simp [question,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨link,_⟩,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact link.down

theorem forwarded {a b r q info} (ok : question a b r = some q)
    (sent : q.atCall.forwarded? = some info) :
    Forward.Valid a b q.atCall.record q.atCall.pc q.atCall.toCall info := by
  simp [question,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact Forward.bound sent

theorem local_record {guards left right qs internal i}
    (plan : Complete guards left right qs internal) (mem : i ∈ internal) :
    guards = true ∧ (∀ q ∈ qs, q.atCall.record ≠ i) ∧
    ∃ a b x y, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records[i]? = some x ∧ b.records[i]? = some y ∧
      x ≠ y ∧ ClosedGuards.Local a b i x y := by
  obtain ⟨a,b,ha,hb,pool,_,_,_,rfl,covered,_⟩ := plan
  obtain ⟨⟨⟨x,y⟩,j⟩,within,hit⟩ := List.mem_filterMap.mp mem
  split at hit
  · rename_i h
    obtain ⟨diff,unused⟩ := h
    cases Option.some.inj hit
    obtain ⟨hx,hy⟩ := List.getElem?_zip_eq_some.mp (List.mk_mem_zipIdx_iff_getElem?.mp within)
    rcases covered _ within with localRow | ⟨q,inq,r,index,_,query⟩
    · obtain ⟨on,proof⟩ := localRow.resolve_left diff
      exact ⟨on,unused,a,b,x,y,ha,hb,pool,hx,hy,diff,proof⟩
    exact False.elim (unused q inq ((points query).1.trans index))
  · contradiction

theorem agreement {guards left right qs internal answers}
    (plan : Complete guards left right qs internal) (ok : responds qs answers) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧
      ∀ t ∈ (a.records.zip b.records).zipIdx, Agreement a.literals t.1.1 t.1.2 t.2 answers := by
  obtain ⟨a,b,ha,hb,pool,len,_,_,_,covered,_⟩ := plan
  refine ⟨a,b,ha,hb,pool,len,?_⟩
  rintro ⟨⟨x,y⟩,i⟩ mem
  rcases covered _ mem with same | ⟨q,inq,r,idx,proof,atCall⟩
  · rcases same with eq | ⟨_,proof⟩
    · exact .inl (.inl eq)
    · exact .inl proof.sound
  obtain ⟨reply,inr,whereAt,post⟩ := answered ok q inq
  obtain ⟨row,pc,req,method⟩ := points atCall
  change r.index = i at idx
  rw [whereAt,idx] at row
  rw [whereAt] at pc method
  obtain ⟨_,x',y',xs,ys,g,h,lft,rgt,_,_,_,_,_,px,py,gx,hy,site,same⟩ := proof
  obtain ⟨_,j,old,new⟩ := site
  obtain ⟨here,_⟩ := List.getElem?_zip_eq_some.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
  rw [idx] at lft rgt
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have ex : x = x' := Option.some.inj (here.symm.trans lft)
  have ey : y = y' := by simpa [ReturnLaw.isolated,inside] using rgt
  subst x' y'
  refine .inr ⟨reply,inr,row,xs,ys,g,h,r.need.label,j,px,py,gx,hy,?_,?_,method,?_⟩
  · rw [pc]; exact old
  · rw [pc]; exact new
  intro H rt alloc s law n plenty
  apply same rt alloc s _ n plenty
  intro u v reach normal
  rw [← pc] at reach
  obtain ⟨value,rest,stack,meets⟩ := law u v reach normal
  rw [req] at post
  exact ⟨value,rest,stack,(covers_iff _ _).mp post value meets⟩

end Flow.Scoped
