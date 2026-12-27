import SiteGlobals

/-! Only an immediate integer is moved. The other operand may evaluate
    a stack expression, but must have a declared producer on success.
    A proposal can put the literal on either side of the comparison. -/
namespace Site
open Flow Flow.Machine

namespace Exec.Stack.Operands

inductive Producer where
  | slot (n : Nat)
  | operation (l : Label)
  deriving DecidableEq

def identify : List Label → Option Producer
  | [⟨"getlocal_WC_0",_,[.word (i+3)]⟩] => some (.slot i)
  | l :: _ =>
    if ["getlocal_WC_1","getinstancevariable","send"].contains l.opcode then some (.operation l)
    else none
  | _ => none

end Exec.Stack.Operands

namespace Exchange

def mode := 8388608

def enabled (args : List String) := args.any (·.startsWith "integer-order:")

-- A literal evaluated earlier can acquire a lower IBF pool index than
-- the name of a field or an argument of a call. Relocate only complete
-- immediate integer records. -1 is already reserved by sliceStop.
def movable (v : IBF.Literal) :=
  v.tag == 245 && v.fields.size == 1 && v.bytes.isEmpty && decide (v ≠ minusOne)

def integers (p : Pool) : Pool :=
  ((p.toList.filter movable).mergeSort fun a b =>
    a.fields[0]?.getD 0 ≤ b.fields[0]?.getD 0).toArray

theorem integers_perm (p : Pool) :
    (integers p).toList.Perm (p.toList.filter movable) := by
  simp only [integers,List.toList_toArray]
  exact List.mergeSort_perm _ _

-- Every such slot still denotes the very same integer, including its
-- sign. Neither marking a symbol as an integer nor dropping a duplicate
-- is a legal permutation. The image checker relocates all references.
theorem literal_value {p q : Pool} {i j : Nat} {v : IBF.Literal}
    (old : p[i]? = some v) (new : q[j]? = some v) (ok : movable v) :
    Flow.Machine.literal p i = Flow.Machine.literal q j := by
  simp [movable] at ok
  simp [Flow.Machine.literal,old,new,ok.1.1.1]

-- Keep existing indices for all other checks. Reserve the two new
-- method IDs individually, only when this family was selected.
def extra (args : List String) (p : Pool) : Pool :=
  (if enabled args then #[symbol "<=",symbol ">="] ++ integers p else #[]) ++ Globals.extra args

theorem reserved_slot {args : List String} {p : Pool} {i : Nat} {v : IBF.Literal}
    (active : enabled args) (old : p[i]? = some v) (ok : movable v) :
    let reserved := atoms ++ extra args p
    ∃ j, reserved.findIdx? (fun l => decide (l = v)) = some j ∧
      ∀ rest : Pool, (reserved ++ rest)[j]? = some v ∧
        Flow.Machine.literal (reserved ++ rest) j = Flow.Machine.literal p i := by
  have moved : v ∈ (integers p).toList := by
    apply (integers_perm p).mem_iff.mpr
    exact List.mem_filter.mpr ⟨by simpa using Array.mem_of_getElem? old,ok⟩
  let reserved := atoms ++ extra args p
  have present : v ∈ reserved := by
    have member : v ∈ integers p := by simpa using moved
    simp [reserved,extra,active,member]
  have hit : reserved.findIdx? (fun x => decide (x = v)) =
      some (reserved.findIdx fun x => decide (x = v)) :=
    Array.findIdx?_eq_some_of_exists ⟨v,present,by simp⟩
  obtain ⟨inside,exactMatch,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
  refine ⟨_,hit,fun rest => ?_⟩
  have eq : (reserved ++ rest)[reserved.findIdx (fun x => decide (x = v))]? = some v := by
    rw [Array.getElem?_append_left inside,Array.getElem?_eq_getElem inside,of_decide_eq_true exactMatch]
  exact ⟨eq,(literal_value old eq ok).symm⟩

inductive Relation where
  | eq | ne | lt | gt | le | ge
  deriving DecidableEq

def Relation.name : Relation → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="

def Relation.index : Relation → Nat
  | .le => atoms.size
  | .ge => atoms.size + 1
  | r => atomId (symbol r.name)

def Relation.call (r : Relation) : Label :=
  ⟨"send",0,[.call (r.index + 1) 16 1 [],.word 0]⟩

def Relation.flip : Relation → Relation
  | .eq => .eq | .ne => .ne | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le

def Relation.eval (r : Relation) (a b : Int) : Bool :=
  match r with
  | .eq => a == b | .ne => a != b | .lt => a < b | .gt => a > b | .le => a ≤ b | .ge => a ≥ b

theorem Relation.symmetric (r : Relation) (a b : Int) : r.eval a b = r.flip.eval b a := by
  cases r <;> simp [eval,flip,gt_iff_lt,ge_iff_le,bne_comm]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  exact eq_comm

def immediate (p : Pool) : Label → Option Int
  | ⟨"putobject_INT2FIX_0_",_,[]⟩ => some 0
  | ⟨"putobject_INT2FIX_1_",_,[]⟩ => some 1
  | ⟨"putobject",_,[.word i]⟩ => do
    let .integer x ← Flow.Machine.literal p i | none
    return x
  | _ => none

structure Change where
  literal : Label
  expression : Array Label
  test : Relation
  back : Bool
  deriving DecidableEq

def Change.pivot (c : Change) : Label :=
  {c.literal with event := (c.expression[0]?.map Label.event).getD 0}

def Change.saved (c : Change) :=
  #[c.pivot] ++ c.expression.modify 0 (fun l => {l with event := 0})

def Change.code (c : Change) (back : Bool) :=
  if back then c.expression ++ #[c.literal,c.test.flip.call]
  else c.saved ++ #[c.test.call]

def Change.declaration (c : Change) (producer : Label → Option String) : Option String := do
  let name ← producer (← c.expression.back?)
  return "integer-order:" ++ name

def Change.valid (c : Change) (args : List String) (p : Pool)
    (producer : Label → Option String) : Bool :=
  c.literal.event == 0 && (immediate p c.literal).isSome &&
    decide (p[c.test.index]? = some (symbol c.test.name)) &&
    decide (p[c.test.flip.index]? = some (symbol c.test.flip.name)) &&
    (c.declaration producer).any args.contains &&
    Exec.Stack.Operands.height c.expression.toList.reverse == some 1 &&
    (Exec.Stack.Operands.identify c.expression.toList.reverse).isSome

-- The unchecked search is deliberately separate from Change.valid
-- and from matching the full code on both sides.
def suggest (p : Pool) (left right : Array Label) (j : Nat) (back : Bool) : Option Change := do
  let first ← left[j]?
  guard (immediate p first).isSome
  let lit := {first with event := 0}
  for i in [j+1:right.size] do
    if right[i]? = some lit then
      let op ← left[i+1]?
      for test in [Relation.lt,.gt,.eq,.ne,.le,.ge] do
        if op = test.call then
          return ⟨lit,right.extract j i,test,back⟩
  none

end Exchange
end Site
