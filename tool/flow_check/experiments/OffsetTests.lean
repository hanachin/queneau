import MatchDispatch
import GuardedReturns
import experiments.Observation

namespace GuardedNumbers.Indexed.Runs
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack Match

-- Concrete external operations for the library fixture only. extra
-- records two global reads interleaved with the two method calls.
abbrev S := State (Frame Nat)
def position := Value.ref 2000
def io := Value.ref 2001
def interrupt := Value.ref 2002
def missing := Value.ref 2003

def showB : Value → Option String
  | .integer n => some (toString n)
  | .nil => some "nil"
  | v => if v == position then some "object" else none

def replace (mode : String) (s : S) : Except (Result (Frame Nat)) S :=
  let write (n : Nat) (z : Value) := Except.ok {s with locals := s.locals.setIfInBounds n z}
  match mode with
  | "late" => .error (.raised io s)
  | "interrupt" => .error (.raised interrupt s)
  | "zero" => write 0 (.integer 0)
  | "negative" => write 0 (.integer (-1))
  | "missing" => write 0 .nil
  | "object" => write 0 position
  | "other" => write 1 (.integer 7)
  | _ => .error .invalid

def table (mode : String) (c : Capture) : Dispatch.Table Nat where
  lookup epoch id := match epoch,id with
    | 1,100 | 3,100 => some ⟨c.byteStart.toNat,c.characterStart,.ref 200,#[]⟩
    | 3,101 => some ⟨0,0,.ref 201,#[]⟩
    | _,_ => none
  chosen which w id := match which with
    | .beginAt => w.extra == 1 && id == 100 && !["first_nil","first_object","early"].contains mode
    | .substring => w.extra == 3 && (id == 100 || id == 101) &&
        ["normal","switch","first_nil","first_object"].contains mode
  finish which w := match which with
    | .beginAt =>
      {w with extra := 2,backref := if mode == "switch" then .ref 101 else w.backref}
    | .substring => {w with extra := 4}

-- Ordinary calls go through the proved dispatch. The fallback covers
-- overrides, intervening slot mutations and exceptional exits only.
def runtime (p : Query) (mode : String) (c : Capture) : Host (Frame Nat) :=
  Dispatch.model (fun w => w.extra+1) (table mode c) {
    vm := fun _ => {
      primitive := fun _ l s =>
        match s.world.extra,s.stack with
        | 1,[.integer 0,.ref 100] =>
          if l != p.call then .error .invalid else
          if mode == "early" then .error (.raised io s) else do
          let v ← match mode with
            | "first_nil" => pure Value.nil
            | "first_object" => pure position
            | _ => throw .invalid
          return {s with stack := [v],world := {s.world with extra := 2}}
        | 3,[.integer 0,.ref 100] =>
          if l != send "[]" 1 then .error .invalid else
          replace mode {s with stack := [.ref 200],world := {s.world with extra := 4}}
        | 4,[.integer 0,.ref 2000] =>
          if l == send ">" 1 then .ok {s with stack := [.bool true]} else .error .invalid
        | 4,[.integer 0,.nil] =>
          if l == send ">" 1 then .error (.raised missing s) else .error .invalid
        | 4,[.ref 2000] | 4,[.nil] =>
          if l == send "positive?" 0 then .error (.raised missing s) else .error .invalid
        | _,_ => .error .invalid
      interrupt := fun _ => .error .invalid
    }
    reason := fun _ _ _ => .error
    payload := fun _ v _ => v
    pop := fun _ v s => .ok (.raised v s)
    capture := fun _ _ _ s => s.world
    restore := fun _ _ _ s t => (s.locals,t.world)
  }

def selection (a : Image) (p : Query) (index : Label) : Bool := Id.run do
  let data := table "normal" ⟨3,1⟩
  let s : S := ⟨[.integer 0,.ref 100],#[],.nil,⟨.ref 100,#[],1⟩⟩
  let served := fun d l t => (Dispatch.resolve d a.pool l t).isSome
  let newer := {s with world := {s.world with extra := 3}}
  let bad := {p.call with operands := [.call (p.method+1) 20 1 [],.word 0]}
  return served data p.call s && served data index newer &&
    !(served data bad s) && !(served data p.call newer) && !(served data index s) &&
    !(served {data with lookup := fun _ _ => none} p.call s) &&
    !(served {data with chosen := fun _ _ _ => false} p.call s) &&
    !(served data p.call {s with stack := [.integer 1,.ref 100]}) &&
    !(served data p.call {s with stack := [.integer 0,.ref 101]}) &&
    !(served data p.call {s with stack := [.integer 0,.nil]}) &&
    !(served data index {newer with stack := [.integer 0,.ref 999]})

-- Run to a particular instruction using the actual edges of this body.
-- A missing instruction, fuel exhaustion or invalid move fails the test.
def untilPC (a : Image) (host : Host (Frame Nat)) (i goal : Nat) :
    Nat → Nat → S → Option (Except Value S)
  | 0,_,_ => none
  | fuel+1,x,s => do
    if x == goal then return .ok s
    let op ← fetch (atIndex a i) x
    guard (host.router.allow a.pool i op.label)
    match (step a.pool (host.vm i) op.label s).2 with
    | .take k v => untilPC a host i goal fuel (Slots.target op k) v
    | .stop (.raised e _) => return .error e
    | _ => none

def comparison (a : Image) (host : Host (Frame Nat)) (i start : Nat)
    (s : S) (changed : Bool) : Option String := do
  let goal := start + (if changed then 5 else 6)
  let name := if changed then "positive?" else ">"
  let op ← fetch (atIndex a i) goal
  guard (op.label.opcode == "branchunless")
  match ← untilPC a host i goal 4 start s with
  | .error e =>
    guard (e == missing)
    return "missing " ++ name
  | .ok after =>
    let [.bool answer] := after.stack | none
    guard (decide (after = {s with stack := [.bool answer]}))
    return s!"{name} {answer}"

def sample (a : Image) (i : Nat) (p : Query) (mode : String) (c : Capture)
    (changed : Bool) : Option String := do
  let q := p.number
  let b := atIndex a i
  let host := runtime p mode c
  let fresh : S := ⟨[],Array.replicate 7 .nil,.nil,⟨.ref 100,#[.nil,.nil,.ref 300],0⟩⟩
  let call ← untilPC a host i q.store.pc 4 p.base fresh
  match call with
  | .error v =>
    guard (v == io)
    return "skip skip skip IOError"
  | .ok returned =>
    let [store] := Local.writes b q.slot (Slots.data b q.slot q.read) | none
    guard (store.pc == q.store.pc)
    let before ← showB (← returned.stack.head?)
    let path ← Slots.feeds? a host i q.slot q.read store 8 returned
    let through ← untilPC a host i q.read 8 q.store.pc returned
    match through with
    | .error e =>
      guard path.isNone
      if e == io then return before ++ " skip skip IOError"
      guard (e == interrupt)
      return before ++ " skip skip Interrupt"
    | .ok after =>
      guard (decide (path = some after))
      guard (after.stack.isEmpty && after.world.extra == 4)
      let used ← showB (← after.locals[q.slot]?)
      let part ← match after.world.parent[2]? with
        | some (Value.ref 200) => some "same"
        | some (Value.ref 201) => some "new"
        | _ => none
      let answer ← comparison a host i q.read after changed
      return s!"{before} {used} {part} {answer}"

def modes := ["normal","first_nil","first_object","early","switch","late","interrupt",
  "zero","negative","missing","object","other"]

def inputs : List (String × Capture) :=
  [("empty",⟨0,0⟩),("ascii",⟨2,2⟩),("wide",⟨4,2⟩),("nul",⟨4,4⟩)]

def compare (a : Image) (i : Nat) (p : Query) (changed : Bool) (file : String) : IO Unit := do
  let mut lines := #[]
  for n in [(-1 : Int),0,1,2] do
    let some resultText := (match offset #[⟨3,1⟩,⟨-1,0⟩] n with
      | some v => showB v
      | none => some "IndexError")
      | throw (IO.userError s!"bad capture {n}")
    lines := lines.push s!"{n} {resultText}\n"
  for (name,c) in inputs do
    for mode in modes do
      let some resultText := sample a i p mode c changed | throw (IO.userError s!"incomplete trace {name} {mode}")
      lines := lines.push s!"{name} {mode} {resultText}\n"
  unless String.join lines.toList == (← IO.FS.readFile file) do
    throw (IO.userError "different reads or comparison in Shellwords")

end GuardedNumbers.Indexed.Runs

namespace GuardedNumbers.Indexed.Fixture
open Flow Flow.Machine Site Site.Exec Site.Exec.Stack

def names := ["shell","direct","capture","second","negative","finish","index","other","bound","local",
  "empty","extra","nested","keywords","splat","callback","receiver","optional","choice","guard","later",
  "another","two","otherLocal","poll","written","branch","rescued","outer","duplicated","redirect","different"]

-- Values to bind to the send, never a generic premise on that name.
def alternative : String → Option (String × String × Int)
  | "capture" => some ("$~","begin",1)
  | "second" => some ("$~","begin",2)
  | "negative" => some ("$~","begin",-1)
  | "finish" => some ("$~","end",0)
  | "index" => some ("$~","[]",0)
  | "other" => some ("$!","begin",0)
  | _ => none

structure Expected where
  index : Nat
  origin : Nat
  store : Nat
  read : Nat
  effects : List Nat
  needed : List Nat

def expected : String → Option Expected
  | "shell" => some ⟨13,4,10,20,[12,15,18],[15]⟩
  | "direct" => some ⟨1,0,6,8,[],[]⟩
  | "later" | "another" => some ⟨1,0,6,15,[8,11],[11]⟩
  | "two" => some ⟨1,0,6,22,[8,11,15,18],[11,18]⟩
  | "otherLocal" => some ⟨1,0,6,16,[8,11],[11]⟩
  | "poll" => some ⟨1,0,6,18,[10,14],[10,14]⟩
  | "outer" => some ⟨2,0,6,16,[8,11,14],[11]⟩
  | "duplicated" => some ⟨1,0,7,13,[9],[9]⟩
  | _ => none

def check (folder nm left right : String) : IO Unit := do
  let x ← Observation.input left
  let y ← Observation.input right
  let laws := ["numeric-predicates","number:b"]
  let some (a,b) ← IO.ofExcept (Site.readPair laws x y)
    | throw (IO.userError s!"{nm}: failed to read input")
  let accepted := Site.Exec.check 128 laws a b
  let selectAt := fun (g,m,n) => (scheme b g m n).audit 128 laws x y
  let selected ← IO.ofExcept (selectAt ("$~","begin",0))
  match expected nm,selected with
  | some e,some rows =>
    let [c] := rows.flatten | throw (IO.userError s!"{nm}: expected one site")
    let p := c.demand
    let q := p.number
    unless rows.length == a.bodies.size && c.index == e.index && p.base == e.origin &&
      q.store.fromPC == e.origin+3 && q.store.pc == e.store && q.read == e.read &&
      c.pc == q.read+2 && p.argument == 0 do
      throw (IO.userError s!"{nm}: unexpected position")
    for image in [a,b] do
      let body := atIndex image c.index
      let before := Slots.requests body q.slot (Slots.data body q.slot q.read)
      unless before.map Op.pc == e.effects && (Match.remaining image c.index q).map Op.pc == e.needed do
        throw (IO.userError s!"{nm}: unexpected effects")
      for wrong in [{p with argument := 1},{p with global := p.method},
                    {p with number := {q with read := q.read+1}},
                    {p with number := {q with store := {q.store with pc := q.store.pc+1}}}] do
        if wrong.Valid image c.index "$~" "begin" then throw (IO.userError s!"{nm}: accepted bad evidence")
    if nm == "shell" then
      for image in [a,b] do
        let body := atIndex image c.index
        let some op := fetch body 15 | throw (IO.userError "no lookup")
        unless image.bodies.size == 15 && q.slot == 0 && producer image.pool body op.label == some "[]" do
          throw (IO.userError "unexpected Shellwords table")
        unless Runs.selection image p op.label do throw (IO.userError "bad dispatch")
      if Site.Exec.check 128 ["numeric-predicates"] a b then
        throw (IO.userError "lost the original numeric premise")
      for request in names.filterMap alternative do
        if (← IO.ofExcept (selectAt request)).isSome then throw (IO.userError s!"bad lookup {repr request}")
      Runs.compare a c.index p false (folder ++ "/rows-0")
      Runs.compare b c.index p true (folder ++ "/rows-1")
  | none,none =>
    unless accepted != ["redirect","different"].contains nm do
      throw (IO.userError s!"{nm}: failed at the wrong stage")
    if let some choice := alternative nm then
      let some cs ← IO.ofExcept (selectAt choice) | throw (IO.userError s!"{nm}: no alternate evidence")
      unless cs.flatten.length == 1 do throw (IO.userError s!"{nm}: bad alternate count")
  | _,_ => throw (IO.userError s!"{nm}: different outcome")

end GuardedNumbers.Indexed.Fixture

open GuardedNumbers.Indexed.Fixture

def main (args : List String) : IO Unit := do
  let dir :: entries := args | throw (IO.userError "missing directory")
  let mut remaining := entries
  for label in names do
    let nm :: fl :: fr :: more := remaining | throw (IO.userError s!"missing {label}")
    remaining := more
    unless label == nm do throw (IO.userError s!"expected {label}, got {nm}")
    check dir nm fl fr
  unless remaining.isEmpty do throw (IO.userError "extra files")
  IO.println "checked indexed numbers and match offsets"
