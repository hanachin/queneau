import BodyHidden
import BodyStrings

/-! The final allocation sees a sequence of bytes and retained values.
    An effectful expression can mutate an earlier, aliased string. Never
    snapshot its contents early. Only immutable or private temporaries
    are eligible for a byte expansion. -/
namespace Site.Exec.Stack.Interpolation
open Flow Flow.Machine

abbrev Atom := Sum UInt8 Value

structure Strings (H : Type) where
  fixed : Value → Option Bytes
  allocate : List Atom → State H → Text.Allocation H

variable {H : Type} (d : Strings H) (p : Pool) (vm : Runtime H)

def expand (v : Value) : List Atom :=
  match d.fixed v with
  | some bs => bs.map Sum.inl
  | none => [.inr v]

inductive Stream (H : Type) where
  | live (base : State H) (log : History) (parts : List Atom)
  | stop (outcome : Result H) (log : History)

def start : Batch H → Stream H
  | .live s log => .live s log []
  | .stop r log => .stop r log

def holds (n : Nat) : Stream H → Batch H → Prop
  | .stop r log, b => b = .stop r log
  | .live s log xs, b =>
    ∃ vs : List Value, vs.length = n ∧ vs.flatMap (expand d) = xs ∧ b = .live (Text.view s vs) log

def appendBytes (bs : Bytes) : Stream H → Stream H
  | .live s log xs => .live s log (xs ++ bs.map Sum.inl)
  | .stop r log => .stop r log

def resume (tail : List Value) (xs : List Atom) : Batch H → Stream H
  | .stop r log => .stop r log
  | .live t hist =>
    match t.stack with
    | [v] => .live {t with stack := tail} hist (xs ++ expand d v)
    | _ => .stop .invalid hist

def feed (m : Stream H) : Pieces.Token → Stream H
  | .byte b => appendBytes [b] m
  | .evaluate ops =>
    match m with
    | .stop r log => .stop r log
    | .live s log xs =>
      resume d s.stack xs (Site.run (scalar p vm) ops (.live {s with stack := []} log))

def output (s : State H) (log : History) (xs : List Atom) : Batch H :=
  match d.allocate xs s with
  | .string v t => .live (put t v) log
  | .raised e t => .stop (.raised e t) log

def finish : Stream H → Batch H
  | .live s log xs => output d s log xs
  | .stop r log => .stop r log

def model : Pieces.Interpreter (Batch H) :=
  ⟨Stream H,start,feed d p vm,holds d,finish d⟩

theorem empty (x : Batch H) : holds d 0 (start x) x := by
  cases x with
  | stop => rfl
  | live => exact ⟨[],rfl,rfl,rfl⟩

theorem bytes (bs : Bytes) (m : Stream H) :
    (bs.map Pieces.Token.byte).foldl (feed d p vm) m = appendBytes bs m := by
  induction bs generalizing m with
  | nil => cases m <;> simp [appendBytes]
  | cons b bs ih =>
    simp only [List.map_cons,List.foldl_cons,ih]
    cases m <;> simp [appendBytes,feed]

variable {d p vm}

theorem push {m : Stream H} {n : Nat} {x : Batch H} {code : Array Label} {bs : Bytes}
    (base : holds d n m x)
    (load : ∀ s log, ∃ v, d.fixed v = some bs ∧
      Site.run (scalar p vm) code (.live s log) = .live (put s v) log) :
    holds d (n+1) (appendBytes bs m) (Site.run (scalar p vm) code x) := by
  cases m with
  | stop r log =>
    change x = .stop r log at base
    subst x
    change Site.run _ _ _ = _
    unfold Site.run
    rw [← Array.foldl_toList]
    exact stopped p vm _ r log
  | live s log xs =>
    obtain ⟨vs,rfl,rfl,rfl⟩ := base
    obtain ⟨v,known,h⟩ := load (Text.view s vs) log
    refine ⟨vs ++ [v],by simp,by simp [expand,known],?_⟩
    rw [h]
    simp [put,Text.view]

end Site.Exec.Stack.Interpolation
