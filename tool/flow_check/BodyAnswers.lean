import BodyPredicate

/-! Distinguish a boolean *value* from a test of truthiness.
    A normal result may be exactly true or false because of the
    operator semantics, or because of a contract on the exact send.
    Neither case assumes that the receiver or arguments are pure. -/
namespace Site.Exec.Answer
open Flow Flow.Machine Site.Predicate

inductive Source where
  | send (label : Label) (name : String)
  | operator (op : Unary)
  deriving DecidableEq

def Source.code : Source → List Label
  | .send l _ => [l]
  | .operator u => u.code

def Source.block : Source → Option Nat
  | .send l _ => ReturnLaw.literalBlock l
  | _ => none

def Source.condition : Source → String
  | .send _ name => "boolean:" ++ name
  | .operator u => u.assumption

def Source.mode : Source → Nat
  | .send .. => 32
  | .operator u => u.flag

def Source.named (p : Pool) : Source → Bool
  | .send l name => ReturnLaw.matchesCall p name l
  | .operator u => decide (p[atomId (symbol u.name)]? = some (symbol u.name))

def Source.allowed (args : List String) (p : Pool) (src : Source) :=
  args.contains src.condition && src.named p

theorem Source.nonempty (src : Source) : src.code ≠ [] := by
  cases src with
  | send => simp [code]
  | operator u => cases u <;> simp [code,Unary.code,Unary.binary]

-- Rebuild the true case either by repeating a read or by loading
-- the known true value. The false case keeps the original fallback.
inductive Rebuild where
  | read (q : Reads.Receiver)
  | literal (src : Source) (load : Label)
  deriving DecidableEq

def Rebuild.first : Rebuild → List Label
  | .read q => q.base.first :: q.calls
  | .literal src _ => src.code

def Rebuild.again : Rebuild → List Label
  | .read q => q.base.next :: q.calls
  | .literal _ load => [load]

def Rebuild.mode : Rebuild → Nat
  | .read .. => Reads.mode
  | .literal src _ => src.mode

theorem Rebuild.nonempty (r : Rebuild) : r.first ≠ [] := by
  cases r with
  | read => simp [first]
  | literal src _ => exact src.nonempty

-- Materializing a boolean on both arms. A negative comparison
-- consumes the value at the current PC and applies ordinary !.
-- A positive one also needs the common origin of an exact boolean.
structure Cast where
  source : Option Source
  positive : Label
  negative : Label
  test : Nat
  otherwise : Nat
  join : Bool
  deriving DecidableEq

def Cast.rule (c : Cast) := c.source.getD (.operator .negate)
def Cast.invert (c : Cast) := c.source.isNone
def Cast.code (c : Cast) := (c.source.map Source.code).getD []
def Cast.replacement (c : Cast) := c.rule.code
def Cast.afterTrue (c : Cast) := c.test+4
def Cast.afterFalse (c : Cast) := c.otherwise+2

variable {H : Type} {p : Pool} {vm : Runtime H} {src : Source} {s t : State H} {log hist : History}

def Returns (p : Pool) (vm : Runtime H) : Source → Prop
  | .operator op => Pred.Standard p vm op
  | .send l _ => ∀ s t, (step p vm l s).2 = .take 0 t →
      ∃ b rest, t.stack = Value.bool b :: rest

theorem exact (auth : src.named p) (law : Returns p vm src)
    (ok : along p vm src.code (.live s log) = .live t hist) :
    ∃ b tail, t.stack = Value.bool b :: tail := by
  cases src with
  | send l name =>
    simp only [along,Source.code,List.foldl_cons,List.foldl_nil] at ok
    cases go : (step p vm l s).2 with
    | stop => simp [scalar,go] at ok
    | take k state =>
      have key : ReturnLaw.matchesCall p name l := auth
      have zero := Pred.first key go
      subst k
      obtain ⟨b,tail,found⟩ := law _ _ go
      simp [scalar,go] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨b,tail,found⟩
  | operator op =>
    have rule : Pred.Rules p vm [op] := by
      intro u mem
      rw [List.mem_singleton.mp mem]
      exact law
    have eq := Pred.evaluated rule s log
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
    rw [Source.code,eq] at ok
    cases h : s.stack with
    | nil => simp [Pred.exit,h] at ok
    | cons v rest =>
      simp [Pred.exit,h,Predicate.apply] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨op.test v,rest,rfl⟩

end Site.Exec.Answer
