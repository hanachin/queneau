import GuardedStack

/-! An independent runtime for the fixed two-call fixture. These
    executions exercise the routing policy used by Forward.whole.
    A successful sample never discharges a contract in that theorem. -/
namespace GuardedNumbers.Forward.VM
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

structure World where
  mode : String
  inject : String
  calls : Nat := 0
  branch : Bool := false

abbrev S := State World
abbrev Effect := Except (Result World) S

def ioError := Value.ref 1000
def interrupt := Value.ref 1001
def missing := Value.ref 1002
def counterexample := Value.ref 1003

def value : Value → String
  | .ref _ => "object"
  | .integer i => toString i
  | .bool v => if v then "t" else "f"
  | .nil => "n"

def values (vs : List Value) := String.join (vs.map fun v => " " ++ value v)

def size (mode : String) (n : Nat) : Value :=
  if n == 1 then (if mode == "skip" then .nil else .integer 8) else
  match mode with
  | "nil" => .nil
  | "false" => .bool false
  | "wrong" => counterexample
  | _ => .integer 0

def name (pool : Machine.Pool) : Label → String
  | ⟨"send",_,[.call (n+1) _ _ [],.word 0]⟩ => (sym pool n).getD ""
  | _ => ""

def primitive (pool : Machine.Pool) (l : Label) (s : S) : Effect :=
  let w := s.world
  match name pool l,s.stack with
  | "stat", .ref 2000 :: rest =>
    let n := w.calls+1
    let t := {s with stack := rest,world := {w with calls := n}}
    if n == 2 && w.mode == "stat" then .error (.raised ioError t)
    else .ok (put t (.ref (3000+n)))
  | "blksize", .ref id :: rest =>
    let n := w.calls
    if id != 3000+n then .error .invalid else
    if n == 2 && w.mode == "raise" then .error (.raised ioError {s with stack := rest})
    else
      let z := size w.mode n
      .ok {s with stack := z :: rest,world := {w with branch := z.truth}}
  | "==", .integer 0 :: z :: rest =>
    .ok {s with stack := .bool (z == .integer 0) :: rest}
  | "zero?", z :: rest =>
    if z == counterexample then .error (.raised missing {s with stack := rest})
    else .ok {s with stack := .bool (z == .integer 0) :: rest}
  | _, _ => .error .invalid

def checkpoint (s : S) : Effect :=
  let point := if s.world.branch then "branch" else "method-leave"
  let t := {s with world := {s.world with branch := false}}
  if point == s.world.inject then
    .error (.raised interrupt {t with world := {t.world with inject := ""}})
  else .ok t

def host (index : Nat) : Host World where
  vm := fun _ => ⟨primitive,checkpoint⟩
  reason := fun _ _ _ => .error
  payload := fun _ v _ => v
  pop := fun _ v s =>
    if s.world.inject == "method-pop" then
      .error (interrupt,{s with world := {s.world with inject := ""}})
    else .ok (.raised v s)
  capture := fun _ _ _ s => s.world
  restore := fun _ _ _ s t => (s.locals,t.world)
  router := {
    selected := fun pool i l => i != index && called pool l == some "size"
    lookup := fun _ _ _ recv _ => if recv == .ref 2000 then some index else none
  }

theorem policy (a : Image) (index : Nat) : routing a index "size" (host index) := by
  intro i l
  simp [host,Router.allow,bne]

def result : Result World → Option String
  | .returned (.bool b) s => some s!"R {b} {s.world.calls}"
  | .returned .nil s => some s!"R nil {s.world.calls}"
  | .raised (.ref 1000) s => some s!"R IOError {s.world.calls}"
  | .raised (.ref 1001) s => some s!"R Interrupt {s.world.calls}"
  | .raised (.ref 1002) s => some s!"R zero? {s.world.calls}"
  | _ => none

def mark (old fresh : History) (op : Op) : Option (List String) := do
  if old == fresh then return []
  let next :: log := fresh | none
  guard (log == old)
  match next with
  | .poll stack =>
    if op.label.opcode == "leave" then return ["P","K method-leave"]
    return ["Q" ++ values stack,"B"]
  | .call _ _ _ _ _ => return []
  | _ => none

def trace (a : Image) (rt : Host World) : Nat → Process World → Option (List String)
  | 0,_ => none
  | n+1,p => do
    let next := Stack.advance a rt p
    match p.top.place with
    | .done answer =>
      if p.rest.isEmpty then return [← result answer]
      trace a rt n next
    | .trap [] token _ =>
      guard (next.top.history == .unwind token :: p.top.history)
      return ["P","K method-pop"] ++ (← trace a rt n next)
    | .trap _ _ _ => none
    | .pc pc s =>
      let op ← fetch (atIndex a p.index) pc
      let parent := (p.rest.head?.map (fun f => toString f.pc)).getD "-"
      let locals := "L " ++ parent ++ values s.locals.toList
      let line := s!"I {pc} {op.label.opcode}" ++ values s.stack
      let checks ← mark p.top.history next.top.history op
      let read := if name a.pool op.label == "blksize" then [s!"V {s.world.calls}"] else []
      return [locals,line] ++ read ++ checks ++ (← trace a rt n next)

def samples (a : Image) (index side : Nat) (inject : String) : Option (List String) := do
  let caller ← definition a "drive"
  let mut lines := []
  for mode in ["both","stat","raise","skip","nil","false","wrong"] do
    let s : S := ⟨[],#[.ref 2000],.ref 2000,⟨mode,inject,0,false⟩⟩
    let rows ← trace a (host index) 128 (start caller 0 s)
    lines := lines ++ [s!"S {side} {mode}"] ++ rows
  return lines

#print axioms policy
end GuardedNumbers.Forward.VM
