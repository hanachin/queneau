import SiteProgram
import ReturnLaw
import StringConversion

/-! A branch inside an otherwise local comparison. Its two exits must
    rejoin at the same boundary. Reuse the projected execution proofs for
    calls and literal conversions, including interrupt checkpoints. -/
namespace Site.Guard
open Flow Flow.Machine Flow.GuardFlow

structure Region where
  start : Nat
  left : Nat
  right : Nat

-- Reindex only a bounded region. The sole boundary instruction is a
-- stack-preserving no-op with no successor, so the terminal trace keeps
-- the complete outgoing state. No jump may bypass this boundary.
def graph (b : Body) (start stop : Nat) : Option Graph := do
  guard (start < stop && stop ≤ b.code.size)
  let boundary := (b.code[stop]?.map Op.pc).getD b.size
  let mut g := #[]
  for i in [start:stop] do
    let op ← b.code[i]?
    let next := i-start+1
    let edges ← match op.dest with
      | some pc => do
        guard (pc == boundary && ["branchunless","branchnil"].contains op.label.opcode)
        pure [stop-start,next]
      | none => do
        match op.label with
        | ⟨"send",_,[.call (_+1) f 0 [],.word 0]⟩ => guard ([16,20,28].contains f)
        | l => guard (["dup","pop","getlocal_WC_0","setlocal_WC_0","putobject",
                       "dupstring","dupchilledstring"].contains l.opcode)
        pure [next]
    g := g.push (i-start,Node.mk op.label edges)
  return (g.push (stop-start,⟨⟨"adjuststack",0,[.word 0]⟩,[]⟩)).toList

def Authorized (args : List String) (p : Pool) (need : Contracts.Need) (kind : Nat) : Prop :=
  (kind = 16 ∧ "string-conversion" ∈ args ∧ StringConversion.conversion p need.label) ∨
  (kind = 32 ∧ ∃ name given, (name,given) ∈ args.filterMap ReturnLaw.parse ∧
    ReturnLaw.matchesCall p name need.label ∧ given.covers need.result)

def authorize (args : List String) (p : Pool) (need : Contracts.Need) :
    Option {kind : Nat // Authorized args p need kind} := do
  if ok : "string-conversion" ∈ args ∧ StringConversion.conversion p need.label then
    return ⟨16,.inl ⟨rfl,ok⟩⟩
  for pair in (args.filterMap ReturnLaw.parse).attach do
    if ok : ReturnLaw.matchesCall p pair.val.1 need.label ∧ pair.val.2.covers need.result then
      return ⟨32,.inr ⟨rfl,_,_,pair.property,ok⟩⟩
  none

def Assumed (args : List String) (p : Pool) {H : Type} (rt : Runtime H) :=
  ("string-conversion" ∈ args → StringConversion.Returns p rt) ∧
  ∀ name given, (name,given) ∈ args.filterMap ReturnLaw.parse → ReturnLaw.Promised p rt name given

theorem requires {args p need kind} (ok : Authorized args p need kind)
    {H : Type} {rt : Runtime H} (laws : Assumed args p rt) (g : Graph) (s : State H) :
    Contracts.Requires p g need rt s := by
  rcases ok with ⟨_,mem,conv⟩ | ⟨_,name,given,mem,call,covers⟩
  · exact StringConversion.satisfies (laws.1 mem) conv s
  · exact ReturnLaw.implies call covers (laws.2 name given mem) s

def Agreement (args : List String) (p : Pool) (g h : Graph) (kind : Nat) :
    Option Contracts.Need → Prop
  | some c => c.pc = 0 ∧ Contracts.Site g h c ∧ Authorized args p c kind ∧
      Contracts.Same p g h 0 Contracts.limit c
  | none => kind = 16 ∧ "string-conversion" ∈ args ∧
      StringConversion.Same p p g h StringConversion.depth 0 0 false

def Agrees (args : List String) (p : Pool) (g h : Graph) (kind : Nat) :=
  ∃ need, Agreement args p g h kind need

structure Decision (args : List String) (p : Pool) (g h : Graph) where
  kind : Nat
  need : Option Contracts.Need
  proof : Agreement args p g h kind need

def Evidence (args : List String) (p : Pool) (a b : Body) (r : Region) (kind : Nat) : Prop :=
  ∃ g h, graph a r.start r.left = some g ∧ graph b r.start r.right = some h ∧
    Agrees args p g h kind

-- Keep the call's postcondition local to a single invocation. A caller
-- with a global promise can always discharge it via requires.
def proveGraphs (args : List String) (p : Pool) (g h : Graph) :
    Option (Decision args p g h) := do
  if let some ⟨c,site,ok⟩ := Contracts.search p g h 0 Contracts.limit then
    if entry : c.pc = 0 then
      if let some ⟨k,allowed⟩ := authorize args p c then
        return ⟨k,some c,⟨entry,site,allowed,ok⟩⟩
  if enabled : "string-conversion" ∈ args then
    let proof ← StringConversion.walk p p g h StringConversion.depth 0 0 false false
    return ⟨16,none,⟨rfl,enabled,proof.down⟩⟩
  none

def prove (args : List String) (p : Pool) (a b : Body) (r : Region) :
    Option {k : Nat // Evidence args p a b r k} := do
  match x : graph a r.start r.left, y : graph b r.start r.right with
  | some g, some h =>
    let ⟨k,c,ok⟩ ← proveGraphs args p g h
    return ⟨k,g,h,x,y,c,ok⟩
  | _, _ => none

-- Candidate bounds are hints only. No opcode or destination is skipped
-- by the proof. j is the first unequal label, not a source location.
def locate (a : Body) (j : Nat) : Option Region := do
  let op ← a.code[j]?
  match op.label.opcode with
  | "branchunless" =>
    -- call, store, load, dup, branch, [pop, reload,] send
    return ⟨j-4,j+4,j+2⟩
  | "dup" =>
    -- call, [dup, branchnil,] send, or literal [&.to_s]
    if (a.code[j-1]?).any (·.label.opcode == "send") then return ⟨j-1,j+3,j+1⟩
    return ⟨j-1,j+3,j⟩
  | "send" => return ⟨j-1,j+1,j⟩
  | _ => none

end Site.Guard
