import experiments.Observation
import experiments.ArrayIndex

/-! Development-only conditional theorem. The three calls below are runtime
    obligations, never facts inferred from an opcode or used for acceptance. -/
open Observation
namespace ArrayEffects
open Flow Flow.Machine ArrayIndex

inductive Measure where
  | length | size | count
  deriving Repr

def Measure.name : Measure → String
  | .length => "length"
  | .size => "size"
  | .count => "count"

def measure (k : Measure) : Label :=
  match k with
  | .length => ⟨"opt_length", 96, [.call 2 28 0 []]⟩
  | .size => ⟨"opt_size", 96, [.call 2 28 0 []]⟩
  | .count => ⟨"opt_send_without_block", 0, [.call 2 28 0 []]⟩

def minus : Label := ⟨"opt_minus", 96, [.call 3 16 1 []]⟩
def aref (mid : Nat) : Label := ⟨"opt_aref", 96, [.call mid 20 1 []]⟩

def before (k : Measure) : Graph :=
  [(0, ⟨⟨"putself",0,[]⟩,[1]⟩), (1, ⟨⟨"putself",0,[]⟩,[2]⟩),
   (2, ⟨measure k,[4]⟩), (4, ⟨⟨"putobject_INT2FIX_1_",0,[]⟩,[5]⟩),
   (5, ⟨minus,[7]⟩), (7, ⟨aref 4,[9]⟩), (9, ⟨⟨"leave",0,[]⟩,[]⟩)]

def after : Graph :=
  [(0, ⟨⟨"putself",0,[]⟩,[1]⟩), (1, ⟨⟨"putobject",0,[.word 1]⟩,[3]⟩),
   (3, ⟨aref 3,[5]⟩), (5, ⟨⟨"leave",0,[]⟩,[]⟩)]

variable {H : Type}

def entry (a : Array Value) (index : Int) : Value :=
  match position a.size index with
  | none => .nil
  | some i => a[i.toNat]?.getD .nil

-- Separate assumptions per send. The state equality fixes locals, self,
-- the stack tail and the entire world, including the array and aliases.
structure Contracts (k : Measure) (p q : Pool) (rt : Runtime H)
    (s : State H) (a : Array Value) : Prop where
  size : rt.primitive p (measure k) {s with stack := [s.self,s.self]} =
    .ok {s with stack := [.integer a.size,s.self]}
  sub : rt.primitive p minus {s with stack := [.integer 1,.integer a.size,s.self]} =
    .ok {s with stack := [.integer (a.size-1 : Int),s.self]}
  left : ∀ i, rt.primitive p (aref 4) {s with stack := [.integer i,s.self]} =
    .ok {s with stack := [entry a i]}
  right : ∀ i, rt.primitive q (aref 3) {s with stack := [.integer i,s.self]} =
    .ok {s with stack := [entry a i]}

private theorem same (a : Array Value) : entry a (a.size-1 : Int) = entry a (-1) := by
  have h : position a.size (a.size-1 : Int) = position a.size (-1) := by
    apply Classical.byContradiction
    intro diff
    have := (position_diff a.size 1 (by decide)).mp diff
    omega
  simp only [entry, h]

theorem runs {k : Measure} {p q : Pool} {rt : Runtime H} {s : State H} {a : Array Value}
    (h : Contracts k p q rt s a) (neg : literal q 1 = some (.integer (-1)))
    (start : s.stack = []) (fuel : Nat) :
    observe (Flow.run (before k) (step p rt) (fuel+7) (some 0) s) =
    observe (Flow.run after (step q rt) (fuel+7) (some 0) s) := by
  have size := advance_send _ _ _ _ _ (by cases k <;> rfl) h.size
  have sub := advance_send _ _ _ _ _ (by rfl) h.sub
  have getL := advance_send _ _ _ _ _ (by rfl) (h.left (a.size-1))
  have getR := advance_send _ _ _ _ _ (by rfl) (h.right (-1))
  have const : advance q rt ⟨"putobject",0,[.word 1]⟩ {s with stack := [s.self]} =
      (false, .take 0 {s with stack := [.integer (-1),s.self]}) := by
    simp [advance,neg]
  have init (pool : Pool) : advance pool rt ⟨"putself",0,[]⟩ s =
      (false, .take 0 {s with stack := [s.self]}) := by simp [advance,start]
  have twice : advance p rt ⟨"putself",0,[]⟩ {s with stack := [s.self]} =
      (false, .take 0 {s with stack := [s.self,s.self]}) := rfl
  have one : advance p rt ⟨"putobject_INT2FIX_1_",0,[]⟩ {s with stack := [.integer a.size,s.self]} =
      (false, .take 0 {s with stack := [.integer 1,.integer a.size,s.self]}) := rfl
  rw [next 1 (init p) rfl, next 2 twice rfl, next 4 size rfl,
      next 5 one rfl, next 7 sub rfl, next 9 getL rfl,
      next 1 (init q) rfl, next 3 const rfl, next 5 getR rfl, same]
  rfl

-- This witness is deliberately narrow: a single straight-line top-level
-- body, including its call flags, events, operand indices and symbols.
def original (k : Measure) (p : Pool) :=
  symbol p 1 k.name && symbol p 2 "-" && symbol p 3 "[]"

def replacement (q : Pool) :=
  symbol q 2 "[]" && decide (literal q 1 = some (.integer (-1)))

def candidate (k : Measure) (left right : IBF.Input) : Bool :=
  fits left (before k) (original k) && fits right after replacement

theorem conditional {left right : IBF.Input} {k : Measure} (ok : candidate k left right) :
    ∃ a b x y xs ys, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.records = [x] ∧ b.records = [y] ∧ Linear.Program x xs ∧ Linear.Program y ys ∧
      original k a.literals = true ∧ replacement b.literals = true ∧
      ∀ {H : Type} (rt : Runtime H) (s : State H) (items : Array Value),
        Contracts k a.literals b.literals rt s items → s.stack = [] → ∀ fuel,
          observe (Linear.execute xs (step a.literals rt) (fuel+7) (some 0) s) =
          observe (Linear.execute ys (step b.literals rt) (fuel+7) (some 0) s) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,x,xs,dl,rl,leftOk,px,lx⟩ := program l
  obtain ⟨b,y,ys,dr,rr,rightOk,py,ly⟩ := program r
  refine ⟨a,b,x,y,xs,ys,dl,dr,rl,rr,px,py,leftOk,rightOk,?_⟩
  intro H rt s items h start fuel
  have neg := of_decide_eq_true (Bool.and_eq_true_iff.mp rightOk).2
  rw [Linear.simulation lx, Linear.simulation ly]
  exact runs h neg start fuel

end ArrayEffects

def main (args : List String) : IO Unit := do
  for dir in args do
    for line in ← IO.FS.lines (dir ++ "/pairs") do
      let [left, right] := line.splitOn " " | throw <| IO.userError "pair"
      let x ← input (dir ++ "/" ++ left)
      let y ← input (dir ++ "/" ++ right)
      let kinds := [ArrayEffects.Measure.length, .size, .count]
      match kinds.find? (fun k => ArrayEffects.candidate k x y) with
      | some k => IO.println k.name
      | none => IO.println "-"
