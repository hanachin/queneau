import SiteIdentity

/-! Names denote the same read only under a declared path. A load is
    never a store, a backreference (getspecial), or a require. Preserve
    both symbol identities, including all other uses of the two names. -/
namespace Site.Globals
open Flow

def mode := 4194304

def program := (symbol "$0",symbol "$PROGRAM_NAME")

def parse (s : String) : Option (IBF.Literal × IBF.Literal) := do
  if s = "program-name-alias" then return program
  -- Split before the dollar so that $: is unambiguous at either end.
  let ["global-alias",a,b] := s.splitOn ":$" | none
  guard (!a.isEmpty && !b.isEmpty && a != b)
  return (symbol ("$" ++ a),symbol ("$" ++ b))

def pairs (args : List String) := args.filterMap parse

def enabled (args : List String) :=
  args.any fun s => s != "program-name-alias" && (parse s).isSome

def extra (args : List String) : Pool := Id.run do
  let mut names := Identity.extra args
  for (x,y) in pairs args do
    for v in [x,y] do
      unless atoms.contains v || names.contains v do names := names.push v
  return names

structure Read where
  first : Nat
  second : Nat
  event : Nat
  shorthand : Bool
  deriving DecidableEq

def Read.index (q : Read) (side : Bool) := if side then q.second else q.first

def Read.label (q : Read) (side : Bool) := word "getglobal" (q.index side) q.event

def Read.mode (q : Read) := if q.shorthand then 512 else Globals.mode

def Read.valid (q : Read) (args : List String) (p : Pool) :=
  match p[q.first]?,p[q.second]? with
  | some a,some b =>
    -- The shorthand is a particular edge. General requests need only
    -- the path itself. Requiring a second general declaration here
    -- would add an unrelated dependency to a path through $0.
    let family := !q.shorthand || (args.contains "program-name-alias" &&
      decide ((a,b) = program ∨ (b,a) = program))
    let key := NamePairs.key (pairs args)
    family && decide (a ≠ b ∧ key a = key b)
  | _,_ => false

theorem path {args : List String} {p : Pool} {q : Read}
    (ok : q.valid args p) :
    ∃ a b, p[q.first]? = some a ∧ p[q.second]? = some b ∧ a ≠ b ∧
      NamePairs.Connected (pairs args) a b := by
  unfold Read.valid at ok
  split at ok
  · obtain ⟨neq,eq⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    exact ⟨_,_,by assumption,by assumption,neq,NamePairs.exact_iff.mp eq⟩
  · contradiction

def suggest (a b : Body) (pc : Nat) (shorthand : Bool) : Option Read := do
  let ⟨"getglobal",e,[.word x]⟩ := (← a.code[pc]?).label | none
  let ⟨"getglobal",_,[.word y]⟩ := (← b.code[pc]?).label | none
  return ⟨x,y,e,shorthand⟩

end Site.Globals
