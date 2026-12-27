import SiteMethods

/-! A normal result can exclude a branch while preserving its producer.
    The destination then need not exist on the other side. No incoming
    edge may enter a deleted test. The word-PC proof rechecks every dup
    and every branch, without assuming that the search succeeded. -/
def Site.Guard.conversionMode := 1048576

namespace Site.Fallthrough
open Flow Predicate Contracts

def mode := 524288

def test (j : Jump) : List Label := [plain "dup",plain j.name]

def extendsInfo (r : Return) : Jump → Bool
  | .ifNil => r.covers .nonNil
  | .ifFalse => r.covers .truthy
  | .ifTrue => false

def passes (r : Return) (xs : List Jump) := xs.all (extendsInfo r)

-- A search hint. There is no limit on the number of consecutive tests.
def scan (b : Body) (i : Nat) : List Jump := Id.run do
  let mut found := []
  let mut pos := i
  for _ in [i:b.code.size] do
    let some x := b.code[pos]? | break
    unless x.label = plain "dup" do break
    let some y := b.code[pos+1]? | break
    let some k := [Jump.ifFalse,.ifNil].find? fun k => decide (y.label = plain k.name) | break
    found := k :: found
    pos := pos+2
  return found.reverse

structure Change where
  call : Label
  name : String
  given : Return
  left : List Jump
  right : List Jump
  conversion : Bool

-- A retained to_s is a separate source of non-nil evidence. Its
-- normal result need not be an exact String for this inference.
def Change.used (c : Change) := if c.conversion then 16 else 32

def Change.old (c : Change) := c.call :: c.left.flatMap test
def Change.new (c : Change) := c.call :: c.right.flatMap test

def Change.permitted (c : Change) (m : Nat) (args : List String) (p : Pool) :=
  (m == 4096 || (m == mode && !c.conversion) || (m == Guard.conversionMode && c.conversion)) &&
    (if c.conversion then args.contains "string-conversion" && StringConversion.conversion p c.call
     else decide ((c.name,c.given) ∈ args.filterMap ReturnLaw.parse)) &&
    ReturnLaw.matchesCall p c.name c.call && passes c.given c.left && passes c.given c.right &&
    decide (c.left ≠ [] ∨ c.right ≠ [])

structure Edit where
  start : Nat
  change : Change

def Edit.check (e : Edit) (m : Nat) (args : List String) (p : Pool) (a b : Body) :=
  e.change.permitted m args p &&
  decide (((a.code.extract e.start (e.start+e.change.old.length)).map Op.label).toList = e.change.old) &&
  decide (((b.code.extract e.start (e.start+e.change.new.length)).map Op.label).toList = e.change.new)

def Edit.left (e : Edit) (a : Body) := collapse a e.start (e.start+e.change.old.length) .fallthrough
def Edit.right (e : Edit) (b : Body) := collapse b e.start (e.start+e.change.new.length) .fallthrough

-- In a chain, inserting a later guard can redirect an earlier one.
-- First consume label changes so the address maps on the two sides
-- agree. Only then consider a retained test with different targets.
-- The checker must still prove that neither target is taken.
def redirected (a b : Body) (i : Nat) : Option Nat := do
  guard (i == a.code.size && i == b.code.size)
  let k ← (Array.range i).find? fun k =>
    (a.code[k]?.bind Op.dest) != (b.code[k]?.bind Op.dest)
  guard (2 ≤ k && decide ((← a.code[k-1]?).label = plain "dup"))
  guard (["branchunless","branchnil"].contains (← a.code[k]?).label.opcode)
  return k-1

def search (m : Nat) (args : List String) (p : Pool) (a b : Body) (i : Nat) : Option Edit := do
  let target := redirected a b i
  let i := target.getD i
  guard (0 < i)
  let l := (← a.code[i-1]?).label
  let left := scan a i
  let right := scan b i
  guard (left != right || target.isSome)
  if m != Guard.conversionMode then
    if let some (name,r) := (args.filterMap ReturnLaw.parse).find? (fun (name,r) =>
        ReturnLaw.matchesCall p name l && passes r left && passes r right) then
      return ⟨i-1,l,name,r,left,right,false⟩
  guard (m != mode && args.contains "string-conversion" && StringConversion.conversion p l)
  return ⟨i-1,l,"to_s",.truthy,left,right,true⟩

end Site.Fallthrough
