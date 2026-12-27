import CallContracts
import SiteProgram

/-! Optional conventions for explicit, zero-argument to_s. A retained
    conversion may raise or have effects. Erasing a conversion needs the
    stronger identity law and evidence of an exact String receiver. -/
namespace StringConversion
open Flow Flow.Machine

def toS : IBF.Literal := ⟨84, #[2,1], "to_s".toUTF8⟩

def conversion (p : Pool) (l : Label) : Bool :=
  match l with
  | ⟨"opt_send_without_block",0,[.call (i+1) 16 0 []]⟩
  | ⟨"send",0,[.call (i+1) 16 0 [],.word 0]⟩ => decide (p[i]? = some toS)
  | _ => false

def string (v : IBF.Literal) : Bool := v.tag == 69 && v.fields[0]?.any (· ≤ 12)

def literalLoad (p : Pool) (l : Label) : Bool :=
  match l.operands with
  | [.word i] => ["dupchilledstring","dupstring","putobject"].contains l.opcode &&
                  p[i]?.any string
  | _ => false

variable {H : Type} {p q : Pool} {g h : Graph} {x y i j k z d : Nat} {l r : Label}

def Exact (isExact : H → Nat → Prop) (s : State H) :=
  ∃ id rest, s.stack = .ref id :: rest ∧ isExact s.world id

-- The String returned by an arbitrary conversion may be a subclass.
-- Use only the implication that a successful return is a reference.
structure Returns (p : Pool) (rt : Runtime H) : Prop where
  returns : ∀ l s t, conversion p l → (step p rt l s).2 = .take 0 t →
    ∃ id rest, t.stack = .ref id :: rest

structure Identity (p : Pool) (rt : Runtime H) (isExact : H → Nat → Prop) : Prop where
  literals : ∀ l s t, literalLoad p l → (step p rt l s).2 = .take 0 t → Exact isExact t
  identity : ∀ l s, conversion p l → Exact isExact s →
    advance p rt l s = (false, .take 0 s)

theorem satisfies {rt : Runtime H} (laws : Returns p rt)
    {c : Contracts.Need} (call : conversion p c.label) (s : State H) :
    Contracts.Requires p g c rt s := by
  intro before after _ ok
  obtain ⟨id,rest,top⟩ := laws.returns _ _ _ call ok
  exact ⟨_, _, top, by cases c.result <;> simp [Contracts.Return.info, Facts.Info.ok]⟩

-- Link only method symbols by value. A shared string keeps its exact
-- slot, encoding, bytes and allocation opcode. Reject other relocations.
def link (p q : Pool) (l : Label) : Option Label := do
  match l.operands with
  | [.call (i+1) flags argc []] =>
    let sym ← q[i]?
    guard (sym.tag == 84 && sym.fields == #[2,1])
    let j ← p.findIdx? (fun v => decide (v = sym))
    return {l with operands := [.call (j+1) flags argc []]}
  | [.word i] =>
    if l.opcode == "adjuststack" && i == 0 then return l
    unless ["getlocal_WC_0","setlocal_WC_0"].contains l.opcode do
      guard (literalLoad p l && decide (p[i]? = q[i]?))
    return l
  | [] =>
    guard (["putself","putnil","putobject_INT2FIX_0_","putobject_INT2FIX_1_",
            "pop","dup","swap","leave"].contains l.opcode)
    return l
  | _ => none

def linked (p q : Pool) (rt : Runtime H) (l : Label) (s : State H) : Event × Move H :=
  match link p q l with
  | some op => step p rt op s
  | none => (⟨l,s.stack,false⟩,.stop .invalid)

def dup : Label := ⟨"dup",0,[]⟩
def test : Label := ⟨"branchnil",0,[]⟩

-- Keep every interrupt checkpoint, the other calls and their inputs,
-- termination, exceptions and the entire state including external effects.
def observe (p : Pool) : Log H → Log H
  | .emit e t =>
    if !e.poll && (conversion p e.label || decide (e.label = dup ∨ e.label = test))
    then observe p t else .emit e (observe p t)
  | .limit s => .limit s
  | .stop r => .stop r
  | .stuck s => .stuck s

def Same (p q : Pool) (g h : Graph) (d x y : Nat) (known : Bool) : Prop :=
  ∀ {H : Type} (rt : Runtime H) exact, Identity p rt exact →
    ∀ (s : State H), (known → Exact exact s) → ∀ n m, 3*d < n → 3*d < m →
      observe p (Flow.run g (step p rt) n (some x) s) =
      observe p (Flow.run h (linked p q rt) m (some y) s)

variable {known : Bool}

private theorem keep (a : g.lookup x = some ⟨l,[i]⟩) (b : h.lookup y = some ⟨r,[j]⟩)
    (eq : link p q r = some l) (tail : Same p q g h d i j (literalLoad p l)) :
    Same p q g h (d+1) x y known := by
  intro H rt exact laws s _ n m hn hm
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      conv => lhs; rw [Flow.run,a]
      conv => rhs; rw [Flow.run,b]
      have linkEq : linked p q rt r s = step p rt l s := by simp [linked,eq]
      simp only [linkEq]
      cases move : step p rt l s with
      | mk event action =>
        cases action with
        | stop => rfl
        | take k t =>
          cases k with
          | succ k =>
            cases n <;> cases m <;> first | omega | rfl
          | zero =>
            have post : literalLoad p l → Exact exact t :=
              fun load => laws.literals _ s t load (congrArg Prod.snd move)
            simp only [List.getElem?_cons_zero,observe,tail rt exact laws t post n m (by omega) (by omega)]

private theorem finish (a : g.lookup x = some ⟨l,[]⟩) (b : h.lookup y = some ⟨r,[]⟩)
    (eq : link p q r = some l) : Same p q g h (d+1) x y known := by
  intro H rt _ _ s _ n m hn hm
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+2 := ⟨n-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m', m = m'+2 := ⟨m-2,by omega⟩
  conv => lhs; rw [Flow.run,a]
  conv => rhs; rw [Flow.run,b]
  have linkEq : linked p q rt r s = step p rt l s := by simp [linked,eq]
  simp only [linkEq]
  cases step p rt l s with
  | mk event action => cases action <;> simp [Flow.run]

private theorem skip (a : g.lookup x = some ⟨l,[i]⟩) (call : conversion p l)
    (tail : Same p q g h d i y false) : Same p q g h (d+1) x y true := by
  intro H rt exact laws s hs n m hn hm
  cases n with
  | zero => omega
  | succ n =>
    rw [Flow.run,a]
    simp only [step,laws.identity l s call (hs rfl), List.getElem?_cons_zero,
      observe,call,Bool.not_false,Bool.true_or,Bool.and_self,if_true]
    exact tail rt exact laws s (by simp) n m (by omega) (by omega)

private theorem guarded (a : g.lookup x = some ⟨dup,[i]⟩)
    (b : g.lookup i = some ⟨test,[z,j]⟩) (c : g.lookup j = some ⟨l,[z]⟩)
    (call : conversion p l) (tail : Same p q g h d z y false) :
    Same p q g h (d+1) x y true := by
  intro H rt exact laws s hs n m hn hm
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+3 := ⟨n-3,by omega⟩
  have copied : observe p (Flow.run g (step p rt) (n+3) (some x) s) =
      observe p (Flow.run g (step p rt) (n+1) (some j) s) := by
    obtain ⟨id,rest,st,_⟩ := hs rfl
    rcases s with ⟨stack,ls,self,w⟩
    change stack = _ at st
    subst stack
    rw [Flow.run,a]
    have duplicate : ∀ s : State H, ∀ v vs, s.stack = v :: vs →
        step p rt dup s = (⟨dup,s.stack,false⟩,.take 0 {s with stack := v :: v :: vs}) := by
      rintro ⟨_,_,_,_⟩ _ _ rfl
      rfl
    simp only [duplicate ⟨.ref id :: rest, ls, self, w⟩ (.ref id) rest rfl]
    simp only [List.getElem?_cons_zero]
    rw [Flow.run,b]
    rfl
  rw [copied,Flow.run,c]
  simp only [step,laws.identity l s call (hs rfl),List.getElem?_cons_zero,
    observe,call,Bool.not_false,Bool.true_or,Bool.and_self,if_true]
  exact tail rt exact laws s (by simp) n m (by omega) (by omega)

-- A successful path must actually erase a conversion. Only a literal
-- just pushed by both programs establishes exact class and identity.
def walk (p q : Pool) (g h : Graph) :
    (d x y : Nat) → (known : Bool) → Bool → Option (PLift (Same p q g h d x y known))
  | 0, _, _, _, _ => none
  | d+1, x, y, known, used => do
    match a : g.lookup x, b : h.lookup y with
    | some ⟨l,[]⟩, some ⟨r,[]⟩ =>
      guard used
      if eq : link p q r = some l then return ⟨finish a b eq⟩
      else none
    | some ⟨l,[i]⟩, _ =>
      if hs : known = true then
        if call : conversion p l then
          let t ← walk p q g h d i y false true
          return ⟨hs.symm ▸ skip a call t.down⟩
        if eq : l = dup then
          match a' : g.lookup i with
          | some ⟨op,[z,j]⟩ =>
            if branch : op = test then
              match c : g.lookup j with
              | some ⟨send,[dst]⟩ =>
                if same : dst = z then
                  if call : conversion p send then
                    let t ← walk p q g h d z y false true
                    return ⟨hs.symm ▸ guarded (eq ▸ a) (branch ▸ a') (same ▸ c) call t.down⟩
              | _ => pure ()
          | _ => pure ()
      match b' : h.lookup y with
      | some ⟨r,[j]⟩ =>
        if eq : link p q r = some l then
          let t ← walk p q g h d i j (literalLoad p l) used
          return ⟨keep a b' eq t.down⟩
        else none
      | _ => none
    | _, _ => none

-- Removing a method symbol can renumber later symbols, local names,
-- the path and the label. In a multi-body image only allow removal
-- at the very end, so no other body has to be relocated.
def compatible (p q : Pool) (single : Bool) (a b : IBF.Frame) : Bool := Id.run do
  if p = q then return GuardIBF.frames a b
  let some i := p.findIdx? (fun v => decide (v = toS)) | return false
  unless p.toList.eraseIdx i = q.toList do return false
  if i == q.size then return GuardIBF.frames a b
  unless single && a.keywords.isEmpty && a.captures.isEmpty && a.paths.isEmpty &&
         q.all (fun v => v.tag == 241 || string v || (v.tag == 84 && v.fields == #[2,1])) do
    return false
  let mut locals := #[]
  for old in a.locals do
    let new := if old < i then old else old-1
    unless old != i && p[old]? = q[new]? do return false
    locals := locals.push new
  let mut metadata := a.metadata
  for slot in [7,9] do
    let some old := a.metadata[slot]? | return false
    let some new := b.metadata[slot]? | return false
    unless old != i && new == (if old < i then old else old-1) && p[old]? = q[new]? do return false
    metadata := metadata.setIfInBounds slot new
  return GuardIBF.frames {a with metadata, locals} b

def depth := 128

def Deleted (a b : IBF.Raw) : Prop :=
  ∃ idx x y xs ys,
    a.records[idx]? = some x ∧ b.records[idx]? = some y ∧ a.records.set idx y = b.records ∧
    compatible a.literals b.literals (a.records.length == 1) x.frame y.frame ∧
    Images.supported x ∧ Images.supported y ∧
    Linear.Program x xs ∧ Linear.Program y ys ∧
    ∀ {H : Type} (rt : Runtime H) exact, Identity a.literals rt exact →
      ∀ (s : State H) n, 3*depth < n →
        observe a.literals (Linear.execute xs (step a.literals rt) n (some 0) s) =
        observe a.literals (Linear.execute ys (linked a.literals b.literals rt) n (some 0) s)

private def deleted (a b : IBF.Raw) (idx : Nat) : Option (PLift (Deleted a b)) := do
  match left : a.records[idx]?, right : b.records[idx]? with
  | some x, some y =>
    if ok : a.records.set idx y = b.records ∧
        compatible a.literals b.literals (a.records.length == 1) x.frame y.frame ∧
        Images.supported x ∧ Images.supported y then
      match hx : Linear.graph x, hy : Linear.graph y with
      | some g, some h =>
        if valid : wellFormed g ∧ wellFormed h then
          let t ← walk a.literals b.literals g h depth 0 0 false false
          return ⟨by
            obtain ⟨xs,px,lx⟩ := Linear.program hx (shape.mp valid.1)
            obtain ⟨ys,py,ly⟩ := Linear.program hy (shape.mp valid.2)
            refine ⟨idx,x,y,xs,ys,left,right,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,px,py,?_⟩
            intro H rt exact laws s n enough
            rw [Linear.simulation lx, Linear.simulation ly]
            exact t.down rt exact laws s (by simp) n n enough enough⟩
        else none
      | _, _ => none
    else none
  | _, _ => none

def Retained (a b : IBF.Raw) : Prop :=
  ∃ idx x y xs ys,
    a.literals = b.literals ∧ a.records[idx]? = some x ∧ b.records[idx]? = some y ∧
    a.records.set idx y = b.records ∧ GuardIBF.frames x.frame y.frame ∧
    Images.supported x ∧ Images.supported y ∧
    Linear.Program x xs ∧ Linear.Program y ys ∧
    ∀ {H : Type} (rt : Runtime H), Facts.Allocations a.literals rt → Returns a.literals rt →
      ∀ (s : State H) n, 2*GuardIBF.depth + Contracts.limit < n →
        GuardFlow.effects (Linear.execute xs (step a.literals rt) n (some 0) s) =
        GuardFlow.effects (Linear.execute ys (step b.literals rt) n (some 0) s)

private def retained (a b : IBF.Raw) (idx : Nat) : Option (PLift (Retained a b)) := do
  let ⟨r,evidence⟩ ← Contracts.provePair a b idx
  if call : conversion a.literals r.need.label then
    return ⟨by
      obtain ⟨pool,x,y,xs,ys,g,h,lx,ry,_,rest,frames,sx,sy,px,py,_,_,_,proof⟩ := evidence
      refine ⟨r.index,x,y,xs,ys,pool,lx,ry,rest,frames,sx,sy,px,py,?_⟩
      intro H rt alloc laws s n bound
      exact proof rt alloc s (satisfies laws call s) n bound⟩
  else none

def check (a b : IBF.Raw) : Option (PLift (Deleted a b ∨ Retained a b)) := do
  guard (a.records.length == b.records.length && a.literals.any (fun v => decide (v = toS)))
  guard (!Site.mayRefine a && !Site.mayRefine b)
  let idx := (a.records.zip b.records).findIdx (fun (u,v) => decide (u ≠ v))
  if let some proof := deleted a b idx then return ⟨.inl proof.down⟩
  let x ← a.records[idx]?
  let y ← b.records[idx]?
  -- An assumption on a call must not activate unrelated guard reductions.
  guard (a.literals = b.literals && !GuardIBF.guarded a.literals x y)
  let proof ← retained a b idx
  return ⟨.inr proof.down⟩

def verify (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.decode left
  let b ← IBF.decode right
  return (check a b).map (fun _ => 1)

theorem binary {left right : IBF.Input} {n : Nat} (ok : verify left right = .ok (some n)) :
    n = 1 ∧ ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      (Deleted a b ∨ Retained a b) := by
  cases hl : IBF.decode left <;> cases hr : IBF.decode right <;>
    simp [verify, hl, hr, bind, Except.bind, pure, Except.pure] at ok
  rename_i a b
  cases h : check a b with
  | none => simp [h] at ok
  | some proof =>
    simp [h] at ok
    exact ⟨by omega,a,b,rfl,rfl,proof.down⟩

end StringConversion
