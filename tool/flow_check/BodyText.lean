import BodyLaws

/-! A string literal, an evaluated argument and optionally another
    operand. Temporary strings need the same bytes, not the same object
    identity. Only the last allocation escapes. Its result, encoding,
    effects and possible exceptional exit must agree. -/
namespace Site.Exec.Text
open Flow Flow.Machine

variable {H : Type} {p : Pool} {vm : Runtime H} {s : State H} {log : History}

inductive Allocation (H : Type) where
  | string (v : Value) (s : State H)
  | raised (v : Value) (s : State H)

structure Strings (H : Type) where
  -- Defined only on compatible, ordinary string operands.
  read : H → Value → Option Bytes
  allocate : Bytes → State H → Allocation H

def output (d : Strings H) (base : State H) (log : History) (bytes : Bytes) : Batch H :=
  match d.allocate bytes base with
  | .string v t => .live (put t v) log
  | .raised e t => .stop (.raised e t) log

-- parts is in source order, while the stack grows at the head.
def Holds (d : Strings H) (base : State H) (log : History) (parts : List Bytes) (x : Batch H) :=
  ∃ values : List Value, values.mapM (d.read base.world) = some parts ∧
    x = .live {base with stack := values.reverse ++ base.stack} log

-- Both instructions consuming the completed operands use ordinary byte
-- concatenation. Effects of argument evaluation are in base, not erased.
def Final (d : Strings H) (p : Pool) (vm : Runtime H) (base : State H) (log : History)
    (op : Label) (x : Batch H) (parts : List Bytes) :=
  Holds d base log parts x ∧ scalar p vm op x = output d base log parts.flatten

def literal (p : Pool) (l : Label) (b : Bytes) :=
  ∃ i v, utf8 p l = some i ∧ p[i]? = some v ∧ v.bytes.data.toList = b

def asString (p : Pool) (vm : Runtime H) (x : Batch H) := run (scalar p vm) convert x

-- Frame condition on the expression producing the dynamic operand.
-- In particular a saved empty literal cannot alter its effects. If it
-- stops, there is no conversion or allocation. Both sides must stop
-- with the same result (including invalid) and history.
def Argument (x y : Batch H) (saved saved' : List Bytes)
    (accept : Strings H → State H → History → Bytes → Prop) : Prop :=
  (∃ e log, x = .stop e log ∧ y = .stop e log) ∨
  ∃ d t log b, Holds d t log (saved ++ [b]) x ∧ Holds d t log (saved' ++ [b]) y ∧ accept d t log b

def lead (p : Pool) (vm : Runtime H) (l : Label) (v : Array Label) (tail : Option Label)
    (start : Batch H) : Prop :=
  let step := scalar p vm
  let x := run step (#[l] ++ v) start
  let y := run step (#[literalPart l] ++ v) start
  ∃ a, literal p l a ∧ Argument x y [a] [a] fun d t log b =>
    let endWith := Final d p vm t log
    let asText := asString p vm y
    match tail with
    | none => endWith (send "+" 1) x [a,b] ∧ endWith (word "concatstrings" 2) asText [a,b]
    | some w =>
      let temp := step (send "+" 1) x
      Holds d t log [a ++ b] temp ∧ Holds d t log [a,b] asText ∧
      ∃ c, literal p w c ∧ endWith (send "+" 1) (step w temp) [a ++ b,c] ∧
        endWith (word "concatstrings" 3) (step (literalPart w) asText) [a,b,c]

def under (v : Array Label) :=
  #[word "putobject" (atoms.size-1) ((v[0]?.map Label.event).getD 0)] ++
    v.modify 0 (fun x => {x with event := 0})

def trail (p : Pool) (vm : Runtime H) (v : Array Label) (l : Label) (tail : Option Label)
    (start : Batch H) : Prop :=
  let step := scalar p vm
  let x := run step v start
  let y := run step (under v) start
  Argument x y [] [[]] fun d t log a =>
    let endWith := Final d p vm t log
    let asText := asString p vm y
    let oldArg := step l x
    let newArg := step (literalPart l) asText
    ∃ b, literal p l b ∧ Holds d t log [[],a] asText ∧
      match tail with
      | none => endWith (send "+" 1) oldArg [a,b] ∧ endWith (word "concatstrings" 3) newArg [[],a,b]
      | some w =>
        let temp := step (send "+" 1) oldArg
        Holds d t log [a,b] oldArg ∧ Holds d t log [a ++ b] temp ∧ Holds d t log [[],a,b] newArg ∧
        ∃ c, endWith (send "+" 1) (step w temp) [a ++ b,c] ∧
          Holds d t log [[],a,b,c] (step w newArg) ∧
          endWith (word "concatstrings" 4) (asString p vm (step w newArg)) [[],a,b,c]

private theorem exit (p : Pool) (vm : Runtime H) (code : Array Label) (e : Result H) (log : History) :
    run (scalar p vm) code (.stop e log) = .stop e log := by
  unfold Site.run
  rw [← Array.foldl_toList]
  exact stopped p vm _ e log

private theorem one (step : Step (Batch H)) (l : Label) (x : Batch H) :
    run step #[l] x = step l x := rfl

private theorem two (step : Step (Batch H)) (l k : Label) (x : Batch H) :
    run step #[l,k] x = step k (step l x) := rfl

private theorem combine {d : Strings H} {x y : Batch H} {l k : Label} {xs ys : List Bytes}
    (left : Final d p vm s log l x xs) (right : Final d p vm s log k y ys)
    (eq : xs.flatten = ys.flatten) : scalar p vm l x = scalar p vm k y := by
  rw [left.2,right.2,eq]

theorem leading {l : Label} {v : Array Label} {tail : Option Label} {start : Batch H}
    (yes : lead p vm l v tail start) :
    run (scalar p vm) (Rule.leading l v tail).old start =
    run (scalar p vm) (Rule.leading l v tail).new start := by
  obtain ⟨a,_,arg⟩ := yes
  simp only [Rule.old,Rule.new]
  rw [append,append _ (#[l] ++ v),append _ (#[literalPart l] ++ v ++ convert),append _ (#[literalPart l] ++ v)]
  rcases arg with ⟨e,log,h,k⟩ | ⟨d,t,log,b,_,_,ok⟩
  · rw [h,k,exit,exit,exit,exit]
  · cases tail with
    | none =>
      obtain ⟨left,right⟩ := ok
      exact combine left right rfl
    | some w =>
      obtain ⟨_,_,c,_,left,right⟩ := ok
      exact combine left right (by simp)

theorem trailing {l : Label} {v : Array Label} {tail : Option Label} {start : Batch H}
    (yes : trail p vm v l tail start) :
    run (scalar p vm) (Rule.trailing v l tail).old start =
    run (scalar p vm) (Rule.trailing v l tail).new start := by
  change run (scalar p vm) (v ++ #[l,send "+" 1] ++ _) start =
    run (scalar p vm) (under v ++ convert ++ #[literalPart l] ++ _) start
  rw [append,append _ v,append,append _ (under v ++ convert),append _ (under v)]
  rcases yes with ⟨e,log,h,k⟩ | ⟨d,t,log,a,_,_,b,_,_,ok⟩
  · rw [h,k,exit,exit,exit,exit,exit]
  · cases tail with
    | none =>
      obtain ⟨left,right⟩ := ok
      exact combine left right (by simp)
    | some w =>
      obtain ⟨_,_,_,c,left,_,right⟩ := ok
      simp only [append,one,two]
      exact combine left right (by simp)

end Site.Exec.Text
