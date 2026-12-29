import FrameContracts

/-! Compose independent methods under one pair of decoded images. A body
    is checked by one validator. A move cannot be used as a contract,
    a contract cannot authorize a move, and no intermediate IBF or extra
    search term participates in the judgment. -/
namespace Site.Exec.Frames.Mixed
open Flow Flow.Machine Stack

def shifted (t : Span) :=
  match t.change with
  | .shift .. => true
  | _ => false

inductive Witness (args : List String) (a b : Image) (i : Nat) :
    Plan → List Span → Prop where
  | regular {w : Plan} (pair : Pair 4096 args a.pool (atIndex a i) (atIndex b i) w)
    (tails : Composed.tailsOK a.pool (atIndex a i) (atIndex b i) w)
    (eligible : w.all (Mixed.eligible w)) : Witness args a b i w []
  | moving {xs : List Span} (valid : validate a.pool (atIndex a i) (atIndex b i) xs)
    (parent : xs.all (Parent.checked a b i)) (moved : xs.any shifted) :
    Witness args a b i (points xs) xs

structure Pick (args : List String) (a b : Image) (i : Nat) where
  plan : Plan
  spans : List Span
  used : Nat
  sound : Witness args a b i plan spans
  blocks : Blocks.check a b i plan
  order : Composed.orderedFrom 0 0 plan

variable {args : List String} {a b : Image} {i n : Nat} {left right : IBF.Input}

private def unchanged (eq : atIndex a i = atIndex b i) : Pick args a b i :=
  ⟨[],[],0,.regular (by rw [eq]; exact .same) rfl rfl,by simp [Blocks.check],rfl⟩

private def moving (args : List String) (a b : Image) (i : Nat) :
    Option (Pick args a b i) := do
  let x := atIndex a i
  let y := atIndex b i
  let xs ← propose x y
  if ok : xs.any shifted ∧ validate a.pool x y xs ∧ xs.all (Parent.checked a b i) ∧
      Blocks.check a b i (points xs) ∧ Composed.orderedFrom 0 0 (points xs) then
    return ⟨points xs,xs,8,.moving ok.2.1 ok.2.2.1 ok.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

def choose (args : List String) (a b : Image) (i : Nat) : Option (Pick args a b i) :=
  if eq : atIndex a i = atIndex b i then some (unchanged eq)
  else match Composed.choose args a b i with
    | none => moving args a b i
    | some c =>
      if ok : c.plan.all (eligible c.plan) then
        some ⟨c.plan,[],c.used,.regular c.sound c.tails ok,c.blocks,c.order⟩
      else none

def maps (args : List String) (a b : Image) : Maps :=
  fun i => ((choose args a b i).map Pick.plan).getD []

def spans (args : List String) (a b : Image) (i : Nat) :=
  ((choose args a b i).map Pick.spans).getD []

private def rowsOK (args : List String) (a b : Image) :=
  let rows := (List.range a.bodies.size).map fun i =>
    (choose args a b i).map fun c => (c.used,c.plan,c.spans)
  rows.all Option.isSome &&
    rows.any (fun row => ((row.map (·.2.2)).getD []).any shifted) &&
    rows.any (fun row => ((row.map (·.2.1)).getD []).any (needsContract ·.part)) &&
    familiesOK 4096 a b (rows.map (·.map Prod.fst))

-- A fast negative filter only. The spans below are always rechecked.
def candidate (a b : Image) :=
  (a.bodies.zip b.bodies).any fun (x,y) =>
    decide (x ≠ y) && (x.code.any (·.label.opcode == "swap") ||
      y.code.any (·.label.opcode == "swap"))

def accept (args : List String) (a b : Image) :=
  !args.isEmpty && decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size) &&
    candidate a b && (List.range a.bodies.size).all (Composed.parentOK a b) &&
    rowsOK args a b && Compatibility.approved args a (maps args a b)

structure Checked (args : List String) (a b : Image) : Prop where
  move : ∃ i < a.bodies.size, ∃ t ∈ spans args a b i, shifted t
  contract : ∃ i < a.bodies.size, ∃ t ∈ maps args a b i, needsContract t.part
  linked : Connections a b (maps args a b)
  parents : ∀ j, j < a.bodies.size → Composed.parentOK a b j
  blocks : ∀ j, Blocks.check a b j (maps args a b j)
  order : ∀ j, Composed.orderedFrom 0 0 (maps args a b j)
  rows : ∀ j, Witness args a b j (maps args a b j) (spans args a b j)
  compatible : Compatibility.approved args a (maps args a b)

theorem checked (ok : accept args a b) : Checked args a b := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨_,pool,size⟩,_⟩,parents⟩,rows⟩,compatible⟩ := ok
  simp only [rowsOK,Bool.and_eq_true,List.all_map,List.all_eq_true,List.any_map,List.any_eq_true,
    Function.comp_apply,Option.isSome_map,List.mem_range] at rows
  have each (j : Nat) : ∃ c, choose args a b j = some c := by
    by_cases lt : j < a.bodies.size
    · exact Option.isSome_iff_exists.mp (rows.1.1.1 j lt)
    have hj : b.bodies.size ≤ j := by omega
    have eq : atIndex a j = atIndex b j := by
      simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt lt),Array.getElem?_eq_none hj]
    exact ⟨unchanged eq,by simp [choose,eq]⟩
  refine ⟨?_,?_,⟨pool,size,?_⟩,parents,?_,?_,?_,compatible⟩
  · simpa [spans,Option.map_map,Function.comp_def] using rows.1.1.2
  · simpa [maps,Option.map_map,Function.comp_def] using rows.1.2
  · intro j
    obtain ⟨c,h⟩ := each j
    simp only [maps,h,Option.map_some,Option.getD_some]
    cases c with
    | mk _ _ _ w _ _ =>
      cases w with
      | regular pair => exact pair.frameMap
      | moving valid => exact (Frames.checked valid).1
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,h,Option.map_some,Option.getD_some] using c.blocks
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,h,Option.map_some,Option.getD_some] using c.order
  · intro j
    obtain ⟨c,h⟩ := each j
    simpa only [maps,spans,h,Option.map_some,Option.getD_some] using c.sound

variable {w : Plan} {xs : List Span} {H : Type} {u : Engine H}

-- Every moved interval is free of internal entries. The restored local
-- targets and both activation-specific addresses are checked in the IBF.
theorem move_site (ev : Checked args a b) {t : Span} (mem : t ∈ spans args a b i)
    {d : Bool} {q : Load} {k : Nat} (m : t.change = .shift d q k) :
    movedOK a.pool (atIndex a i) (atIndex b i) t d q k ∧ Parent.checked a b i t ∧
    links (maps args a b i) t.u t.v ∧ obligations (maps args a b) i = [] := by
  have each {w : Plan} {xs : List Span} (row : Witness args a b i w xs) (member : t ∈ xs) :
      movedOK a.pool (atIndex a i) (atIndex b i) t d q k ∧ Parent.checked a b i t ∧
      links w t.u t.v ∧ w.filter (needsContract ·.part) = [] := by
    cases row with
    | regular => contradiction
    | moving valid parent _ =>
      have nonempty : xs ≠ [] := by intro h; simp [h] at member
      simp only [validate,Index.relation_eq,Bool.and_eq_true,List.all_eq_true] at valid
      have point := valid.2 t member
      simp only [Frames.checkUsing,m,Bool.and_eq_true] at point
      refine ⟨point.2,List.all_eq_true.mp parent t member,?_,?_⟩
      · simpa [links,points,nonempty] using point.1
      · simp [List.filter_eq_nil_iff,points,Span.point,needsContract]
  exact each (ev.rows i) mem

theorem addresses (ev : Checked args a b) {t : Span} (mem : t ∈ spans args a b i)
    {l : Bool} {n k : Nat} (m : t.change = .shift l (.parent n) k) :
    ∃ addr, Parent.valid a i t.u n k addr ∧ Parent.valid b i t.v n k addr :=
  Parent.same (move_site ev mem m).2.1 m

-- Every operation outside the local machine is retained throughout
-- this body, even if a different body uses a contract at the same PC.
theorem unmasked (ev : Checked args a b) {t : Span} (mem : t ∈ spans args a b i)
    (side : Bool) (pc : Nat) : Trace.mask (maps args a b) side i pc = false := by
  have each {w : Plan} {xs : List Span} (row : Witness args a b i w xs) (member : t ∈ xs) :
      w.any (Trace.interior side pc) = false := by
    cases row with
    | regular => contradiction
    | moving => simp [points,List.any_map,Function.comp_def,Trace.interior,Span.point]
  exact each (ev.rows i) mem

-- Connect the local computation to both unmodified executions. Even
-- with a malicious router the visit journal and poll history are
-- unchanged all the way to the next real PC.
private theorem exit_at {x y k : Nat} {d : Bool} {q : Load} {s : State H} {log : History}
    (straightLine : straight (atIndex a i) (active (atIndex a i) y) y x (moved d q k).toList)
    (free : q.independent k) (rest : List (Saved H)) (vs : Journal H)
    {v old read : Value} {tail : List Value} (top : s.stack = v :: tail)
    (has : s.locals[k]? = some old) (found : q.value a.pool (u.parent i) s = some read) :
    ∃ n, 0 < n ∧ walk (Frames.advance a u) n (embed i rest vs ⟨.pc x s,log⟩) =
      embed i rest vs ⟨.pc y {s with locals := s.locals.setIfInBounds k v,stack := read :: tail},log⟩ := by
  let rt := withParent (u.parent i) (service u.host i)
  obtain ⟨n,pos,path⟩ := following a.pool rt straightLine (moved_pass ..) s log
  have value : along a.pool rt.vm (moved d q k).toList (.live s log) =
      .live {s with locals := s.locals.setIfInBounds k v,stack := read :: tail} log := by
    have both := transfer_of_load a.pool (u.parent i) (u.host.vm i) free s log top has found
    unfold along
    rw [Array.foldl_toList]
    cases d
    · exact both.2
    · exact both.1
  rw [value] at path
  exact ⟨n,pos (moved_pos q k d),path.embed (Frames.embeds a u i rest vs)⟩

-- Describe the common exit value when the source and destination
-- exist. The main equivalence theorem also covers invalid inputs.
theorem at_store (ev : Checked args a b) {t : Span} (mem : t ∈ spans args a b i)
    {d : Bool} {q : Load} {k : Nat} (m : t.change = .shift d q k)
    (u : Engine H) (l r : List (Saved H)) (s : State H) (log : History) (vs : Journal H)
    {v old read : Value} {tail : List Value} (top : s.stack = v :: tail)
    (has : s.locals[k]? = some old) (found : q.value a.pool (u.parent i) s = some read) :
    let out := {s with locals := s.locals.setIfInBounds k v,stack := read :: tail}
    ∃ n p, 0 < n ∧ 0 < p ∧
      walk (Frames.advance a u) n (embed i l vs ⟨.pc t.x s,log⟩) = embed i l vs ⟨.pc t.u out,log⟩ ∧
      walk (Frames.advance b u) p (embed i r vs ⟨.pc t.y s,log⟩) = embed i r vs ⟨.pc t.v out,log⟩ := by
  have ok := (move_site ev mem m).1
  have free := (slots ok).2.2.2.2.2
  simp only [movedOK,Bool.and_eq_true] at ok
  obtain ⟨n,hn,h⟩ := exit_at (log := log) ok.1.2 free l vs top has found
  rw [ev.linked.pool] at found
  obtain ⟨p,hp,g⟩ := exit_at (log := log) ok.2 free r vs top has found
  exact ⟨n,p,hn,hp,h,g⟩

-- In particular, the next WC_1 store runs with the entire incoming
-- state, not just the value being stored. Its effects, calls and
-- exceptions remain subject to the normal transition relation.
theorem next_write (ev : Checked args a b) {t : Span} (mem : t ∈ spans args a b i)
    {l : Bool} {n k : Nat} (m : t.change = .shift l (.parent n) k)
    (u : Engine H) (r r' : List (Saved H)) (s : State H) (log : History) (vs : Journal H) :
    ∃ addr, Parent.valid a i t.u n k addr ∧ Parent.valid b i t.v n k addr ∧
      (addr.dest.parent →
        (Trace.drive a u (Trace.mask (maps args a b) true) (embed i r vs ⟨.pc t.u s,log⟩)).2 =
          (i,addr.dest.label,s,log) :: vs ∧
        (Trace.drive b u (Trace.mask (maps args a b) false) (embed i r' vs ⟨.pc t.v s,log⟩)).2 =
          (i,addr.dest.label,s,log) :: vs) := by
  obtain ⟨addr,first,last⟩ := addresses ev mem m
  refine ⟨addr,first,last,?_⟩
  intro parent
  have external : localOp addr.dest.label = false := by
    simp [Parent.Store.label,parent,localOp,word]
  exact ⟨Trace.retained (Parent.addresses first).2.2.2.2.1 (unmasked ev mem true _) external,
    Trace.retained (Parent.addresses last).2.2.2.2.1 (unmasked ev mem false _) external⟩

theorem separate (ev : Checked args a b) {j : Nat}
    {t : Span} (mem : t ∈ spans args a b i) (move : shifted t)
    {z : Point} (law : z ∈ obligations (maps args a b) j) : i ≠ j := by
  rintro rfl
  cases kind : t.change <;> simp [shifted,kind] at move
  rw [(move_site ev mem kind).2.2.2] at law
  contradiction

-- A regular body may need both a contract and a retained leave,
-- as in an endless slice returned by a method. A move in another
-- body must not bypass the two-sided check on those intervals.
theorem disjoint (ev : Checked args a b) {t z : Point} {e : Nat}
    (mem : t ∈ maps args a b i) (kind : t.part = .terminal e)
    (other : z ∈ maps args a b i) (need : needsContract z.part) :
    let s := Composed.span (maps args a b i) t.x t.y e
    ∃ u v, Composed.finish z.part = some (u,v) ∧ z.x < u ∧ z.y < v ∧
      (u ≤ s.x ∧ v ≤ s.y ∨ s.u ≤ z.x ∧ s.v ≤ z.y) := by
  have tails {w xs} (row : Witness args a b i w xs) :
      Composed.tailsOK a.pool (atIndex a i) (atIndex b i) w := by
    cases row with
    | regular _ ok => exact ok
    | moving =>
      apply List.all_eq_true.mpr
      intro z member
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
      rfl
  exact Composed.disjoint_of_tails (tails (ev.rows i)) mem kind other need

-- Check against exactly the terms of this pass. In a numeric search
-- pass, Numbers.receipt separately justifies every non-declared site.
theorem authorized_site (ev : Checked args a b) {t : Point} (mem : t ∈ maps args a b i) :
    NumberAdmission.ordinary args a i t := by
  have each {x y : Body} {w : Plan} (row : Pair 4096 args a.pool x y w)
      (eq : x = atIndex a i) (member : t ∈ w) : NumberAdmission.ordinary args a i t := by
    cases row with
    | same => contradiction
    | changed v =>
      have valid := v.checked
      simp only [Exec.validate,Bool.and_eq_true,List.all_eq_true] at valid
      have here := valid.2 t member
      cases kind : t.part <;> simp [NumberAdmission.ordinary,kind]
      simp only [Exec.checkPoint,Exec.checkUsing,kind,Bool.and_eq_true,eq] at here
      exact here.1.1.1.2
  suffices ∀ {w xs}, Witness args a b i w xs → t ∈ w → NumberAdmission.ordinary args a i t from
    this (ev.rows i) mem
  intro w xs row member
  cases row with
  | regular pair => exact each pair rfl member
  | moving =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    rfl

private theorem progress {f : Maps} (conn : Connections a b f) {i j k : Nat}
    {l r : List (Saved H)} (pending : Pending f l r) (visits : Journal H)
    {s : State H} {log : History} (row : Witness args a b i w xs)
    (ident : f i = w) (order : Composed.orderedFrom 0 0 (f i)) (pc : links (f i) j k)
    (facts : ∀ t ∈ obligations f i, t.x = j →
      Need args a.pool (reading (u.parent i) (u.host.vm i)) s log t.part ∧
      localOnly (Trace.inlineAt u a.pool i) t.part) :
    Trace.Progress a b u f (embed i l visits ⟨.pc j s,log⟩)
      (embed i r visits ⟨.pc k s,log⟩) := by
  cases row with
  | regular pair _ ok =>
    rw [← ident] at pair ok
    exact regular conn pending visits pair order ok pc facts
  | moving valid =>
    refine Trace.transit conn pending visits ?_ ?_
    · simp [Trace.mask,ident,points,List.any_map,Function.comp_def,Trace.interior,Span.point]
    · rw [ident] at pc ⊢
      exact (Frames.checked valid).2 (u.parent i) (service u.host i) j k pc s log

theorem agreement (ev : Checked args a b) {x y : Run H}
    (entry : Related (maps args a b) x y) (facts : Inputs args a (maps args a b) u x) :
    Trace.Agreement a b u (maps args a b) x y := by
  apply Trace.agreement
  apply Trace.sync ev.linked entry
  intro n i l r j k s log visits pending pc seen
  exact progress ev.linked pending visits (ev.rows i) rfl (ev.order i) pc
    (facts n i l j s log seen)

def decidePair (check : Image → Image → Bool) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if check a b then return some (count a b)
  return none

theorem decoded {gate : Image → Image → Bool}
    (ok : decidePair gate (readPair args left right) = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ gate a b ∧ n = count a b := by
  cases h : readPair args left right <;>
    simp [decidePair,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · exact ⟨a,b,rfl,by assumption,by cases ok; rfl⟩
  · cases ok

def verify (args : List String) (left right : IBF.Input) :=
  decidePair (accept args) (readPair args left right)

theorem binary (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ n = count a b ∧ Checked args a b ∧
      ∀ {H : Type} (u : Engine H) (i j k : Nat) (s : State H),
        ((j = 0 ∧ k = 0) ∨
          (j,k) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a (maps args a b) u (entry i j s) →
        Trace.Agreement a b u (maps args a b) (entry i j s) (entry i k s) := by
  obtain ⟨a,b,h,pass,length⟩ := decoded ok
  have ev := checked pass
  refine ⟨a,b,h,length,ev,?_⟩
  intro H u i j k s first facts
  refine agreement ev ⟨⟨.nil,.pc ?_⟩,rfl⟩ facts
  rcases first with ⟨rfl,rfl⟩ | opt
  · exact (ev.linked.bodies i).entry
  · exact (ev.linked.bodies i).optional.2 _ opt

end Site.Exec.Frames.Mixed
