import Machine

/-! Must facts about the top of the stack and the current local frame.
    No assumption is made about the return type of a Ruby method. -/
namespace Flow.Facts
open Machine

structure Info where
  nonNil : Bool := false
  nonFalse : Bool := false
  falsy : Bool := false

def Info.ok (i : Info) (v : Value) :=
  (i.nonNil = true → v ≠ .nil) ∧ (i.nonFalse = true → v ≠ .bool false) ∧
  (i.falsy = true → v.truth = false)

def known (v : Value) : Info := ⟨decide (v ≠ .nil), decide (v ≠ .bool false), !v.truth⟩
def truthy : Info := ⟨true, true, false⟩

structure Cell where
  info : Info := {}
  slot : Option Nat := none

structure Env where
  stack : List Cell := []
  locals : Nat → Info := fun _ => {}
  copied : Bool := false
  same : Nat → Nat → Bool := fun i j => i == j

def Fits (ls : Array Value) : List Cell → List Value → Prop
  | [], _ => True
  | _ :: _, [] => False
  | c :: cs, v :: vs =>
    c.info.ok v ∧ (∀ i, c.slot = some i → ls[i]? = some v) ∧ Fits ls cs vs

variable {H : Type} {pool : Pool} {rt : Runtime H} {f : Env} {s t : State H}

-- A missing slot cannot carry a non-nil fact. The default is only a
-- logical witness: localSlot still fails on any out-of-bounds access.
structure Holds (f : Env) (s : State H) : Prop where
  stack : Fits s.locals f.stack s.stack
  slots : ∀ i, (f.locals i).ok (s.locals[i]?.getD .nil)
  copies : f.copied = true → ∃ v vs, s.stack = v :: v :: vs
  aliases : ∀ i j, f.same i j = true → s.locals[i]? = s.locals[j]?

theorem empty (s : State H) : Holds {} s :=
  ⟨trivial, fun _ => by simp [Info.ok], by simp, by simp⟩

def Env.push (f : Env) (c : Cell) : Env := {f with stack := c :: f.stack, copied := false}
def Env.pop (f : Env) : Env := {f with stack := f.stack.tail, copied := false}
def Env.dup (f : Env) : Env :=
  match f.stack with
  | [] => {copied := true}
  | c :: _ => {f with stack := c :: f.stack, copied := true}

-- Forget which local the value came from. Values still on the operand
-- stack keep their own facts even when their old local is overwritten.
def detached (cells : List Cell) := cells.map fun c => {c with slot := none}

theorem Fits.detach {ls ls' : Array Value} {cs : List Cell} {vs : List Value}
    (fit : Fits ls cs vs) : Fits ls' (detached cs) vs := by
  induction cs generalizing vs with
  | nil => trivial
  | cons c cs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      exact ⟨fit.1, by simp, ih fit.2.2⟩

-- A successful dup leaves two copies even when the original value came
-- from an unknown send. A write consumes one. The surviving copy now
-- names the freshly written slot. No equality between two calls is used.
def link (i : Nat) : List Cell → List Cell
  | [] => [{slot := some i}]
  | c :: cs => {c with slot := some i} :: cs

theorem Fits.linked {ls : Array Value} {cs : List Cell} {vs : List Value} {v : Value}
    {i : Nat} (fit : Fits ls cs (v :: vs)) (slot : ls[i]? = some v) :
    Fits ls (link i cs) (v :: vs) := by
  cases cs with
  | nil => exact ⟨by simp [Info.ok],by simpa using slot,trivial⟩
  | cons => exact ⟨fit.1,by simpa using slot,fit.2.2⟩

-- Substitute the actual source of the stored value at either end of
-- a query. A write from an untracked stack cell severs just the links
-- to its destination. No Ruby method (including ==) is consulted.
def Env.afterWrite (f : Env) (i a b : Nat) : Bool :=
  if a = i then
    if b = i then true
    else (f.stack.head?.bind Cell.slot).any fun j => f.same j b
  else if b = i then (f.stack.head?.bind Cell.slot).any fun j => f.same a j
  else f.same a b

theorem Holds.source (hs : Holds f s) {v : Value} {vs : List Value}
    (top : s.stack = v :: vs) {i : Nat} (slot : f.stack.head?.bind Cell.slot = some i) :
    s.locals[i]? = some v := by
  have fit := hs.stack
  rw [top] at fit
  cases e : f.stack with
  | nil => simp [e] at slot
  | cons c cs =>
    rw [e] at fit
    exact fit.2.1 i (by simpa [e] using slot)

theorem Holds.afterWrite (hs : Holds f s) {v : Value} {vs : List Value}
    (top : s.stack = v :: vs) {i : Nat} (valid : i < s.locals.size)
    (a b : Nat) (same : f.afterWrite i a b = true) :
    (s.locals.setIfInBounds i v)[a]? = (s.locals.setIfInBounds i v)[b]? := by
  by_cases ia : a = i
  · subst a
    by_cases ib : b = i
    · subst b; rfl
    cases src : f.stack.head?.bind Cell.slot with
    | none => simp [Env.afterWrite, ib, src] at same
    | some j =>
      have eq := hs.aliases j b (by simpa [Env.afterWrite, ib, src] using same)
      simpa [Array.getElem?_setIfInBounds, valid, ib, Ne.symm ib, hs.source top src] using eq
  by_cases ib : b = i
  · subst b
    cases src : f.stack.head?.bind Cell.slot with
    | none => simp [Env.afterWrite, ia, src] at same
    | some j =>
      have eq := hs.aliases a j (by simpa [Env.afterWrite, ia, src] using same)
      simpa [Array.getElem?_setIfInBounds, valid, ia, Ne.symm ia, hs.source top src] using eq
  simpa [Array.getElem?_setIfInBounds, ia, ib, Ne.symm ia, Ne.symm ib] using
    hs.aliases a b (by simpa [Env.afterWrite, ia, ib] using same)

def Env.write (f : Env) (i : Nat) : Env :=
  let info := (f.stack.head?.getD {}).info
  let tail := detached f.stack.tail
  {stack := if f.copied then link i tail else tail,
   locals := fun j => if j = i then info else f.locals j,
   same := f.afterWrite i}

-- On the fall-through edge of branchunless the tested value is truthy.
-- For branchnil only nil is excluded. Taken edges may run an interrupt.
def refine (f : Env) (op : String) (edge : Nat) : Env :=
  if edge != 1 then {} else
  match f.stack.head?.bind Cell.slot with
  | none => f.pop
  | some i =>
    {f.pop with locals := fun j =>
      if !f.same i j then f.locals j
      else if op == "branchunless" then truthy
      else if op == "branchnil" then {f.locals j with nonNil := true}
      else f.locals j}

theorem Holds.pop {v : Value} {vs : List Value} (hs : Holds f s)
    (h : s.stack = v :: vs) : Holds f.pop {s with stack := vs} := by
  obtain ⟨hfit, hl, _, same⟩ := hs
  refine ⟨?_, hl, by simp [Env.pop], same⟩
  simp only [Env.pop, h] at *
  cases e : f.stack with
  | nil => trivial
  | cons c cs =>
    rw [e] at hfit
    exact hfit.2.2

theorem Holds.lookup (hs : Holds f s) {i : Nat} (present : (f.locals i).nonNil) :
    ∃ v, s.locals[i]? = some v ∧ (f.locals i).ok v := by
  have info := hs.2 i
  cases h : s.locals[i]? with
  | none => exact False.elim (info.1 present (by simp [h]))
  | some v => exact ⟨v, rfl, by simpa [h] using info⟩

theorem Holds.read (hs : Holds f s) {i : Nat} {v : Value} (read : s.locals[i]? = some v) :
    Holds (f.push ⟨f.locals i, some i⟩) {s with stack := v :: s.stack} := by
  exact ⟨⟨by simpa [read] using hs.2 i, by simpa using read, hs.1⟩, hs.2, by simp [Env.push], hs.aliases⟩

theorem Holds.write (hs : Holds f s) {v : Value} {vs : List Value}
    (top : s.stack = v :: vs) {i : Nat} {old : Value} (read : s.locals[i]? = some old) :
    Holds (f.write i) {s with stack := vs, locals := s.locals.setIfInBounds i v} := by
  refine ⟨?_, ?_, by simp [Env.write],
    hs.afterWrite top (Array.getElem?_eq_some_iff.mp read).choose⟩
  · have tail := Fits.detach (ls' := s.locals.setIfInBounds i v) (hs.pop top).1
    simp only [Env.write]
    split
    · rename_i copied
      obtain ⟨w,more,twice⟩ := hs.copies copied
      rw [top] at twice
      obtain ⟨rfl,rfl⟩ := List.cons.inj twice
      exact tail.linked (by simp [(Array.getElem?_eq_some_iff.mp read).choose])
    · exact tail
  intro j
  simp only [Array.getElem?_setIfInBounds, Env.write]
  by_cases same : j = i
  · subst j
    have hi := (Array.getElem?_eq_some_iff.mp read).choose
    simp only [hi, ↓reduceIte, Option.getD_some]
    have fit := hs.1
    rw [top] at fit
    cases e : f.stack with
    | nil => simp [Info.ok]
    | cons c cs =>
      rw [e] at fit
      simpa using fit.1
  · simpa [same, Ne.symm same] using hs.2 j

theorem Holds.refine (hs : Holds f s) {v : Value} {vs : List Value}
    (top : s.stack = v :: vs) {op : String} (fall : branch op v = false) :
    Holds (refine f op 1) {s with stack := vs} := by
  have hp := hs.pop top
  simp [Facts.refine]
  split
  · exact hp
  rename_i i hi
  refine ⟨hp.1, ?_, hp.3, hp.aliases⟩
  intro j
  have old := hs.2 j
  by_cases same : f.same i j = true
  · have current := (hs.aliases i j same).symm.trans (hs.source top hi)
    simp only [current, same, Option.getD_some] at old ⊢
    by_cases h : op = "branchunless"
    · subst op
      cases v with
      | bool b => cases b <;> simp_all [branch, Value.truth, truthy, Info.ok]
      | _ => simp_all [branch, Value.truth, truthy, Info.ok]
    by_cases h' : op = "branchnil"
    · subst op
      simp [branch] at fall
      simpa [Info.ok] using And.intro fall old.2
    simpa [h,h'] using old
  · simpa [same] using old

-- Contract for successful VM allocations only. In particular a Ruby send,
-- even one called new, to_s, nil? or lstat!, never qualifies.
def creates (l : Label) : Bool :=
  ["duphash", "duparray", "dupstring", "dupchilledstring",
   "newarray", "newhash", "newrange", "concatstrings"].contains l.opcode

def Allocations (pool : Pool) (rt : Runtime H) : Prop :=
  ∀ l s k t, creates l = true → (advance pool rt l s).2 = .take k t →
    ∃ v vs, t.stack = v :: vs ∧ v.truth = true

def Transfer (pool : Pool) (l : Label) (f : Env) :=
  {post : Nat → Env // ∀ {H : Type} (rt : Runtime H) (s t : State H) (k : Nat),
    Allocations pool rt → Holds f s → (advance pool rt l s).2 = .take k t → Holds (post k) t}

private theorem read_ok {idx k : Nat} (hs : Holds f s)
    (go : localSlot true idx s = .take k t) :
    Holds (f.push ⟨f.locals (idx-3), some (idx-3)⟩) t := by
  unfold localSlot at go
  split at go
  · contradiction
  split at go
  · contradiction
  rename_i v h
  cases go
  exact hs.read h

private theorem write_ok {idx k : Nat} (hs : Holds f s)
    (go : localSlot false idx s = .take k t) : Holds (f.write (idx-3)) t := by
  unfold localSlot at go
  split at go
  · contradiction
  split at go
  · contradiction
  rename_i prev read
  simp only [Bool.false_eq_true, ↓reduceIte] at go
  split at go
  · contradiction
  rename_i v vs top
  cases go
  exact hs.write top read

private theorem push_ok (hs : Holds f s) (v : Value) :
    Holds (f.push ⟨known v, none⟩) {s with stack := v :: s.stack} :=
  ⟨⟨by simp [Info.ok, known], by simp, hs.1⟩, hs.2, by simp [Env.push], hs.aliases⟩

private def pushResult (s : State H) (v : Value) : Move H :=
  .take 0 {s with stack := v :: s.stack}

private def constant (p : Pool) (l : Label) (f : Env) (v : Value)
    (eq : ∀ {H} (rt : Runtime H) (s : State H), (advance p rt l s).2 = pushResult s v) :
    Transfer p l f :=
  ⟨fun _ => f.push ⟨known v, none⟩, by
    intro H rt s t k _ hs go
    rw [eq] at go
    cases go
    exact push_ok hs v⟩

private def branching (p : Pool) (l : Label) (f : Env)
    (eq : ∀ {H} (rt : Runtime H) (s t : State H), (advance p rt l s).2 = .take 1 t →
      ∃ v vs, s.stack = v :: vs ∧ branch l.opcode v = false ∧ t = {s with stack := vs}) :
    Transfer p l f :=
  ⟨refine f l.opcode, by
    intro H rt s t k _ hs go
    by_cases h : k = 1
    · subst k
      obtain ⟨v, vs, top, fall, rfl⟩ := eq rt s t go
      exact hs.refine top fall
    · simp [refine, h, empty]⟩

private theorem fallthrough {op : String} {e : Nat}
    (opOk : op = "branchif" ∨ op = "branchunless" ∨ op = "branchnil")
    (go : (advance pool rt ⟨op,e,[]⟩ s).2 = .take 1 t) :
    ∃ v vs, s.stack = v :: vs ∧ branch op v = false ∧ t = {s with stack := vs} := by
  rcases s with ⟨_ | ⟨v,vs⟩,ls,self,w⟩
  · rcases opOk with rfl | rfl | rfl <;> contradiction
  refine ⟨v, vs, rfl, ?_⟩
  cases hb : branch op v with
  | false =>
    have eq : (advance pool rt ⟨op,e,[]⟩ ⟨v::vs,ls,self,w⟩).2 =
        .take 1 ⟨vs,ls,self,w⟩ := by
      rcases opOk with rfl | rfl | rfl <;> simp [advance, hb]
    rw [eq] at go
    cases go
    exact ⟨rfl,rfl⟩
  | true =>
    have eq : (advance pool rt ⟨op,e,[]⟩ ⟨v::vs,ls,self,w⟩).2 =
        (advance pool rt ⟨"jump",0,[]⟩ ⟨vs,ls,self,w⟩).2 := by
      rcases opOk with rfl | rfl | rfl <;> simp [advance, hb]
    rw [eq] at go
    change (match rt.interrupt _ with
      | .ok u => Action.take 0 u
      | .error err => Action.stop err) = .take 1 t at go
    split at go <;> cases go

private def fallback (p : Pool) (l : Label) (f : Env) : Transfer p l f :=
  if h : creates l then
    ⟨fun _ => { stack := [⟨truthy, none⟩] }, by
      intro H rt s t k alloc _ go
      obtain ⟨v, vs, top, ok⟩ := alloc _ _ _ _ h go
      refine ⟨?_, (empty t).2, by simp, (empty t).aliases⟩
      simp only [top, Fits]
      cases v with
      | bool b => cases b <;> simp_all [Value.truth, Info.ok, truthy]
      | _ => simp_all [Value.truth, Info.ok, truthy]⟩
  else ⟨fun _ => {}, fun _ _ t _ _ _ _ => empty t⟩

def infer (p : Pool) (f : Env) : (l : Label) → Transfer p l f
  | ⟨"getlocal_WC_0",_,[.word i]⟩ | ⟨"getlocal",_,[.word i, .word 0]⟩ =>
    ⟨fun _ => f.push ⟨f.locals (i-3), some (i-3)⟩, fun _ _ _ _ _ hs go => read_ok (idx := i) hs go⟩
  | ⟨"setlocal_WC_0",_,[.word i]⟩ | ⟨"setlocal",_,[.word i, .word 0]⟩ =>
    ⟨fun _ => f.write (i-3), fun _ _ _ _ _ hs go => write_ok (idx := i) hs go⟩
  | ⟨"putnil",_,[]⟩ => constant p _ f .nil (fun _ _ => rfl)
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ => constant p _ f (.integer 0) (fun _ _ => rfl)
  | ⟨"putobject_INT2FIX_1_",_,[]⟩ => constant p _ f (.integer 1) (fun _ _ => rfl)
  | ⟨"putobject",e,[.word i]⟩ =>
    match h : literal p i with
    | some v => constant p _ f v (by
      intro H rt s
      simp [advance, h, pushResult])
    | none => fallback p _ f
  | ⟨"branchif",_,[]⟩ => branching p _ f (fun _ _ _ => fallthrough (.inl rfl))
  | ⟨"branchunless",_,[]⟩ => branching p _ f (fun _ _ _ => fallthrough (.inr (.inl rfl)))
  | ⟨"branchnil",_,[]⟩ => branching p _ f (fun _ _ _ => fallthrough (.inr (.inr rfl)))
  | ⟨"pop",_,[]⟩ => ⟨fun _ => f.pop, by
    intro H rt s t k _ hs go
    rcases s with ⟨_ | ⟨v,vs⟩,ls,self,w⟩
    · contradiction
    change Action.take 0 (State.mk vs ls self w) = Action.take k t at go
    cases go
    exact hs.pop rfl⟩
  | ⟨"dup",_,[]⟩ => ⟨fun _ => f.dup, by
    intro H rt s t k _ hs go
    rcases s with ⟨_ | ⟨v,vs⟩,ls,self,w⟩
    · contradiction
    change Action.take 0 (State.mk (v::v::vs) ls self w) = Action.take k t at go
    cases go
    unfold Env.dup
    split
    · exact ⟨trivial,(empty _).2,(fun _ => ⟨v,vs,rfl⟩),(empty _).aliases⟩
    rename_i c cs stack
    have fit := hs.1
    rw [stack] at fit
    exact ⟨⟨fit.1, fit.2.1, hs.1⟩, hs.2,(fun _ => ⟨v,vs,rfl⟩),hs.aliases⟩⟩
  | l => fallback p l f

end Flow.Facts
