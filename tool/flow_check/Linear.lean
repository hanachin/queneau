import Flow
import IBF

/-! The input to the flow pass is a pair of streams. In particular a call
    occupies a VM word, but its operand is *not* in the IBF code stream.
    Decode just the instructions with a known control transfer. -/
namespace Flow.Linear

structure Tape where
  code : List Nat
  calls : List Nat
  count : Nat

def empty : Tape := ⟨[], [], 0⟩
def tape (b : IBF.Body) : Tape := ⟨b.code.toList, b.calls.toList, b.count⟩

inductive Form where
  | exit
  | relative
  | words (n : Nat)
  | send
  | block
  deriving DecidableEq

inductive Args where
  | exit
  | relative (off : Nat)
  | words (values : List Nat)
  | send (mid flags argc : Nat) (keys : List Nat)
  | block (mid flags argc : Nat) (keys : List Nat) (child : Nat)

structure Insn where
  id : Nat
  name : String
  event : Nat
  args : Args

private def straight (op : String) : Bool :=
  ["putself", "putnil", "putobject_INT2FIX_0_", "putobject_INT2FIX_1_", "pop", "dup",
   "swap", "anytostring", "putobject", "getlocal_WC_0", "getlocal_WC_1", "setlocal_WC_0",
   "setlocal_WC_1", "getglobal", "opt_getconstant_path", "topn", "newarray", "newhash", "newrange",
   "concatstrings", "dupstring", "dupchilledstring", "checkmatch", "opt_reverse", "getlocal",
   "setlocal", "getinstancevariable", "getspecial", "opt_newarray_send",
   "objtostring", "opt_send_without_block", "opt_eq", "opt_aref", "opt_length", "opt_plus",
   "opt_and", "opt_minus", "opt_mult", "opt_mod", "opt_le", "opt_lt", "opt_gt", "opt_ge",
   "opt_empty_p", "opt_or", "opt_nil_p", "opt_not", "opt_size", "opt_ltlt",
   "opt_regexpmatch2", "opt_succ", "adjuststack", "duphash", "duparray"].contains op

def form (op types : String) : Option Form := do
  if op == "leave" then
    guard (types == "")
    return .exit
  if ["jump", "branchif", "branchunless", "branchnil"].contains op then
    guard (types == "O")
    return .relative
  if op == "send" && types == "CS" then return .block
  guard (straight op)
  if types == "C" then return .send
  guard (!types.contains 'C' && !types.contains 'O' && !types.contains 'S')
  return .words types.length

def Args.form : Args → Form
  | .exit => .exit
  | .relative _ => .relative
  | .words xs => .words xs.length
  | .send .. => .send
  | .block .. => .block

def Args.width : Args → Nat
  | .exit => 0
  | .relative _ | .send .. => 1
  | .block .. => 2
  | .words xs => xs.length

def Insn.width (i : Insn) := 1 + i.args.width

def Insn.label (i : Insn) : Label :=
  ⟨i.name, i.event, match i.args with
    | .exit | .relative _ => []
    | .words xs => xs.map Operand.word
    | .send m f a keys => [.call m f a keys]
    | .block m f a keys c => [.call m f a keys,.word c]⟩

-- Independently spell out how to reconstruct the original streams.
def Args.prepend (s : Tape) : Args → Tape
  | .exit => s
  | .relative off => {s with code := off :: s.code}
  | .words xs => {s with code := xs ++ s.code}
  | .send m f a keys =>
    ⟨s.code, m :: f :: a :: keys.length :: (keys ++ s.calls), s.count + 1⟩
  | .block m f a keys c =>
    ⟨c :: s.code, m :: f :: a :: keys.length :: (keys ++ s.calls), s.count + 1⟩

def Insn.prepend (i : Insn) (rest : Tape) : Tape :=
  let s := i.args.prepend rest
  {s with code := i.id :: i.event :: s.code}

def Insn.Typed (i : Insn) : Prop :=
  ∃ types, IBF.opcodes[i.id]? = some (i.name, types) ∧
    form i.name types = some i.args.form ∧ types.length = i.args.width

def operands (s : Tape) : Form → Option (Args × Tape)
  | .exit => some (.exit, s)
  | .relative => do
    let off :: more := s.code | none
    guard (off < 2^64)
    return (.relative off, {s with code := more})
  | .words n => do
    guard ((s.code.take n).length == n)
    return (.words (s.code.take n), {s with code := s.code.drop n})
  | .send => do
    let mid :: flags :: argc :: n :: more := s.calls | none
    guard (mid ≠ 0 && s.count > 0 && (more.take n).length == n)
    return (.send mid flags argc (more.take n), ⟨s.code, more.drop n, s.count - 1⟩)
  | .block => do
    let child :: code := s.code | none
    let mid :: flags :: argc :: n :: more := s.calls | none
    guard (mid ≠ 0 && child ≠ 0 && s.count > 0 && (more.take n).length == n)
    return (.block mid flags argc (more.take n) child, ⟨code, more.drop n, s.count - 1⟩)

def one (s : Tape) : Option (Insn × Tape) := do
  let id :: event :: code := s.code | none
  let (op, types) ← IBF.opcodes[id]?
  let kind ← form op types
  let (args, next) ← operands {s with code} kind
  guard (types.length == args.width)
  return (⟨id, op, event, args⟩, next)

private theorem operands_sound {s rest : Tape} {k : Form} {a : Args}
    (h : operands s k = some (a, rest)) :
    a.prepend rest = s ∧ a.form = k := by
  cases s with
  | mk code calls count =>
    cases k with
    | exit =>
      simp [operands] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | relative =>
      cases code with
      | nil => simp [operands] at h
      | cons off more =>
        simp [operands, guard, failure] at h
        split at h <;> simp_all
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    | words n =>
      by_cases len : min n code.length = n <;> simp [operands, len, guard, failure] at h
      rcases h with ⟨rfl, rfl⟩
      simp [Args.prepend, Args.form, len]
    | send =>
      match calls with
      | m :: f :: c :: n :: rest =>
        by_cases ok : (m ≠ 0 ∧ count > 0) ∧ (rest.take n).length = n
        · obtain ⟨⟨hm, hc⟩, len⟩ := ok
          simp [operands, hm, hc, len, guard] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Args.prepend, Args.form, len, Nat.sub_add_cancel hc]
        · simp [operands, guard, failure, Bool.and_eq_true] at h
          split at h <;> simp_all
      | [] | [_] | [_,_] | [_,_,_] => simp [operands] at h
    | block =>
      cases code with
      | nil => simp [operands] at h
      | cons c more =>
        match calls with
        | m :: f :: a :: n :: rest =>
          by_cases ok : ((m ≠ 0 ∧ c ≠ 0) ∧ count > 0) ∧ (rest.take n).length = n
          · obtain ⟨⟨⟨hm,hc⟩,hn⟩,len⟩ := ok
            simp [operands,hm,hc,hn,len,guard] at h
            rcases h with ⟨rfl, rfl⟩
            simp [Args.prepend, Args.form, len, Nat.sub_add_cancel hn]
          · simp [operands, guard, failure, Bool.and_eq_true] at h
            split at h <;> simp_all
        | [] | [_] | [_,_] | [_,_,_] => simp [operands] at h

theorem one_sound {s rest : Tape} {i : Insn} (h : one s = some (i, rest)) :
    i.prepend rest = s ∧ i.Typed := by
  cases s with
  | mk code calls count =>
    match code with
    | [] | [_] => simp [one] at h
    | id :: event :: more =>
      cases schema : IBF.opcodes[id]? with
      | none => simp [one, schema] at h
      | some pair =>
        obtain ⟨op, types⟩ := pair
        cases shape : form op types with
        | none => simp [one, schema, shape] at h
        | some k =>
          cases ops : operands ⟨more, calls, count⟩ k with
          | none => simp [one, schema, shape, ops] at h
          | some pair =>
            obtain ⟨args, next⟩ := pair
            obtain ⟨recovered, valid⟩ := operands_sound ops
            by_cases w : types.length = args.width <;> simp [one, schema, shape, ops, w, guard, failure] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨by simp [Insn.prepend, recovered], types, schema, by rw [valid, shape], w⟩


-- The fast path is tail-recursive. The specification below reconstructs
-- the entire tape, including every unreachable instruction.
private def scan : Nat → Tape → List Insn → Option (List Insn)
  | 0, _, _ => none
  | fuel+1, s, acc =>
    if s.code.isEmpty then
      if s.calls.isEmpty && s.count == 0 then some acc.reverse else none
    else match one s with
      | none => none
      | some (i, rest) => scan fuel rest (i :: acc)

def encode (xs : List Insn) := xs.foldr Insn.prepend empty

private theorem scan_sound {fuel : Nat} {s : Tape} {acc out : List Insn}
    (h : scan fuel s acc = some out) :
    ∃ xs, out = acc.reverse ++ xs ∧ encode xs = s ∧ ∀ i ∈ xs, i.Typed := by
  induction fuel generalizing s acc with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [scan] at h
    split at h
    · rename_i stop
      split at h
      · rename_i complete
        cases s
        simp_all [empty, encode]
      · contradiction
    · split at h
      · contradiction
      · rename_i i rest ok
        obtain ⟨xs, eq, recovered, typed⟩ := ih h
        obtain ⟨first, valid⟩ := one_sound ok
        refine ⟨i :: xs, by simp [eq], ?_, ?_⟩
        · change i.prepend (encode xs) = s
          rw [recovered, first]
        · exact List.forall_mem_cons.mpr ⟨valid, typed⟩

def words (xs : List Insn) := (xs.map Insn.width).sum

def decode (b : IBF.Body) : Option (List Insn) := do
  let xs ← scan (b.code.size+1) (tape b) []
  if words xs = b.size then return xs else none

theorem decode_sound {b : IBF.Body} {xs : List Insn} (h : decode b = some xs) :
    encode xs = tape b ∧ words xs = b.size ∧ ∀ i ∈ xs, i.Typed := by
  cases hs : scan (b.code.size+1) (tape b) [] with
  | none => simp [decode, hs] at h
  | some ys =>
    obtain ⟨zs, eq, back, typed⟩ := scan_sound hs
    simp at eq
    subst ys
    by_cases fits : words zs = b.size <;> simp [decode, hs, fits] at h
    subst xs
    exact ⟨back, fits, typed⟩

-- OFFSET in MRI 4.1 is signed long, relative to the next PC. The
-- implementation uses naturals and checks underflow before subtracting.
def target (pc off : Nat) : Option Nat :=
  if off ≥ 2^64 then none
  else if off < 2^63 then some (pc + 2 + off)
  else if 2^64 - off ≤ pc+2 then some (pc + 2 - (2^64 - off))
  else none

def signed (off : Nat) : Int :=
  if off < 2^63 then off else (off : Int) - 2^64

theorem target_iff {pc off dst : Nat} :
    target pc off = some dst ↔ off < 2^64 ∧ (dst : Int) = pc + 2 + signed off := by
  unfold target signed
  repeat' split
  all_goals simp <;> omega

-- Reference semantics: fetch by absolute word offset, then perform signed
-- arithmetic on integers. No graph or relation is consulted.
def fetch (pc : Nat) : Nat → List Insn → Option Insn
  | _, [] => none
  | base, i :: xs =>
    if pc == base then some i else fetch pc (base + i.width) xs

def control (pc : Nat) (i : Insn) : Option Node := do
  let next := pc + i.width
  match i.args with
  | .exit => return ⟨i.label, []⟩
  | .relative off =>
    let d : Int := next + signed off
    if off ≥ 2^64 ∨ d < 0 then none
    else if i.name = "jump" then return ⟨i.label, [d.toNat]⟩
    else return ⟨i.label, [d.toNat, next]⟩
  | _ => return ⟨i.label, [next]⟩

def node (pc : Nat) (i : Insn) : Option Node := do
  match i.args with
  | .exit => return ⟨i.label, []⟩
  | .relative off =>
    let dst ← target pc off
    let tail := if i.name == "jump" then [] else [pc+2]
    return ⟨i.label, dst :: tail⟩
  | .send .. => return ⟨i.label, [pc+2]⟩
  | .block .. => return ⟨i.label, [pc+3]⟩
  | .words xs => return ⟨i.label, [pc+1+xs.length]⟩

theorem node_correct (pc : Nat) (i : Insn) : node pc i = control pc i := by
  obtain ⟨id, op, event, arg⟩ := i
  cases arg with
  | exit | send | block => rfl
  | words xs => simp [node, control, Insn.width, Args.width, Nat.add_assoc]
  | relative off =>
    simp only [node, control, Insn.width, Args.width]
    by_cases valid : off < 2^64 ∧ 0 ≤ (pc : Int) + 2 + signed off
    · have eq : target pc off = some ((pc : Int) + 2 + signed off).toNat :=
        target_iff.mpr ⟨valid.1, Int.toNat_of_nonneg valid.2⟩
      by_cases jump : op = "jump" <;> simp [eq, jump, show ¬off ≥ 2^64 by omega,
        show ¬(pc : Int) + 2 + signed off < 0 by omega]
    · have eq : target pc off = none := by
        cases ht : target pc off with
        | none => rfl
        | some d => have := target_iff.mp ht; omega
      simp [eq, show off ≥ 2^64 ∨ (pc : Int) + 2 + signed off < 0 by omega]

def starts : Nat → List Insn → List Nat
  | _, [] => []
  | base, i :: xs => base :: starts (base+i.width) xs

private def lower : Nat → List Insn → Graph → Option Graph
  | _, [], acc => some acc.reverse
  | pc, i :: xs, acc =>
    match node pc i with
    | none => none
    | some n => lower (pc+i.width) xs ((pc,n) :: acc)

def blockGraph (b : IBF.Body) : Option Graph := do
  let xs ← decode b
  lower 0 xs []

-- A send with a literal block needs the child's identity and an explicit
-- scope for repeated callbacks. Do not admit it through ordinary flow.
def graph (b : IBF.Body) : Option Graph :=
  (blockGraph b).filter (fun g => g.all fun x => x.2.label.opcode != "send")

theorem extended {b : IBF.Body} {g : Graph} (ok : graph b = some g) : blockGraph b = some g := by
  exact (Option.filter_eq_some_iff.mp ok).1

private theorem lower_sound {base : Nat} {xs : List Insn} {acc g : Graph}
    (h : lower base xs acc = some g) :
    ∃ rows : Graph, g = acc.reverse ++ rows ∧ rows.map Prod.fst = starts base xs ∧
      ∀ pc, rows.lookup pc = (fetch pc base xs).bind (control pc) := by
  induction xs generalizing base acc with
  | nil =>
    simp [lower] at h
    exact ⟨[], by simp [h, starts, fetch]⟩
  | cons i xs ih =>
    rw [lower] at h
    split at h
    · contradiction
    · rename_i n hn
      obtain ⟨rows, eq, positions, lookup⟩ := ih h
      refine ⟨(base,n) :: rows, by simp [eq], by simp [positions, starts], ?_⟩
      rw [node_correct] at hn
      intro pc
      by_cases atPc : pc = base
      · subst pc
        simp [fetch, hn]
      · simp [List.lookup_cons, fetch, beq_eq_false_iff_ne.mpr atPc, lookup]

theorem block_graph_sound {b : IBF.Body} {g : Graph} (ok : blockGraph b = some g) :
    ∃ xs, decode b = some xs ∧ encode xs = tape b ∧ words xs = b.size ∧
      (∀ i ∈ xs, i.Typed) ∧ g.map Prod.fst = starts 0 xs ∧
      ∀ pc, g.lookup pc = (fetch pc 0 xs).bind (control pc) := by
  cases hd : decode b with
  | none => simp [blockGraph, hd] at ok
  | some xs =>
    simp [blockGraph, hd] at ok
    obtain ⟨rows, eq, startsEq, lookup⟩ := lower_sound ok
    simp at eq
    subst rows
    obtain ⟨back, size, typed⟩ := decode_sound hd
    exact ⟨xs, rfl, back, size, typed, startsEq, lookup⟩

theorem graph_sound {b : IBF.Body} {g : Graph} (ok : graph b = some g) :
    ∃ xs, decode b = some xs ∧ encode xs = tape b ∧ words xs = b.size ∧
      (∀ i ∈ xs, i.Typed) ∧ g.map Prod.fst = starts 0 xs ∧
      ∀ pc, g.lookup pc = (fetch pc 0 xs).bind (control pc) := by
  exact block_graph_sound (extended ok)

end Flow.Linear

namespace Flow.Linear

/-- Direct execution reads only the linear instruction sequence. -/
def atWord (xs : List Insn) (pc : Nat) : Option Node :=
  (fetch pc 0 xs).bind (control pc)

def Closed (xs : List Insn) : Prop :=
  ∀ pc n, atWord xs pc = some n → ∀ dst ∈ n.edges, ∃ next, atWord xs dst = some next

def Program (b : IBF.Body) (xs : List Insn) : Prop :=
  decode b = some xs ∧ encode xs = tape b ∧ words xs = b.size ∧
    (∀ i ∈ xs, i.Typed) ∧ Closed xs

theorem block_program {b : IBF.Body} {g : Graph} (ok : blockGraph b = some g) (valid : ValidGraph g) :
    ∃ xs, Program b xs ∧ ∀ pc, g.lookup pc = atWord xs pc := by
  obtain ⟨xs, dec, back, size, typed, _, lookup⟩ := block_graph_sound ok
  refine ⟨xs, ⟨dec, back, size, typed, ?_⟩, lookup⟩
  intro pc n here dst edge
  unfold atWord at *
  rw [← lookup] at here
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp here
  rw [← lookup]
  exact valid.2 (pc,n) (by rw [eq]; simp) dst edge

theorem program {b : IBF.Body} {g : Graph} (ok : graph b = some g) (valid : ValidGraph g) :
    ∃ xs, Program b xs ∧ ∀ pc, g.lookup pc = atWord xs pc := by
  exact block_program (extended ok) valid

variable {σ α ε : Type}

def execute (xs : List Insn) (step : Label → σ → ε × Action σ α) :
    Nat → Option Nat → σ → Trace σ α ε
  | 0, _, s => .limit s
  | _ + 1, none, s => .stuck s
  | n + 1, some pc, s =>
    match atWord xs pc with
    | none => .stuck s
    | some u =>
      let (e, action) := step u.label s
      .emit e (match action with
        | .stop result => .stop result
        | .take k s' => execute xs step n u.edges[k]? s')

theorem simulation {xs : List Insn} {g : Graph} (lookup : ∀ pc, g.lookup pc = atWord xs pc)
    (step : Label → σ → ε × Action σ α) (fuel : Nat) (pc : Option Nat) (s : σ) :
    execute xs step fuel pc s = run g step fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ n ih =>
    cases pc with
    | none => rfl
    | some p =>
      rw [execute, run, lookup]
      cases atWord xs p with
      | none => rfl
      | some u =>
        simp only
        cases step u.label s with
        | mk e action =>
          cases action with
          | stop => rfl
          | take k s' => exact congrArg (Trace.emit e) (ih _ _)

/-- A direct execution of either body has the same trace. No graph
    or certificate occurs in the conclusion. -/
theorem direct {a b : IBF.Body} {g h : Graph} {r : Relation}
    (left : graph a = some g) (right : graph b = some h)
    (vg : ValidGraph g) (vh : ValidGraph h) (strong : Strong g h r) :
    ∃ xs ys, Program a xs ∧ Program b ys ∧
      ∀ (step : Label → σ → ε × Action σ α) fuel s,
        execute xs step fuel (some 0) s = execute ys step fuel (some 0) s := by
  obtain ⟨xs, pa, ha⟩ := program left vg
  obtain ⟨ys, pb, hb⟩ := program right vh
  refine ⟨xs, ys, pa, pb, ?_⟩
  intro step fuel s
  rw [simulation ha, simulation hb, strong.runs]

end Flow.Linear
