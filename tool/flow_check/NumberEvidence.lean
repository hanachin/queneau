import NumberStores
import BodyRequirements

/-! Discharge a comparison at one checked pair of reads. A matching
    name, a preceding assignment somewhere in the body, or a different
    block using the same name is insufficient. -/
namespace Site.Exec.Stack.NumberEvidence
open Flow Flow.Machine Origin

structure Read where
  slot : Nat
  event : Nat
  test : Test
  deriving DecidableEq

def Read.label (r : Read) := word "getlocal_WC_0" (r.slot+3) r.event

-- The load is a retained instruction. The changed interval starts
-- at the zero literal on the left and the predicate on the right.
def read : Part → Option Read
  | .law _ (.number load t) _ _ =>
    match load.toList with
    | [⟨"getlocal_WC_0",e,[.word (n+3)]⟩] => some ⟨n,e,t⟩
    | _ => none
  | _ => none

def retains (a : Image) (i pc : Nat) (r : Read) : Bool :=
  let b := atIndex a i
  decide (2 ≤ pc ∧ fetch b (pc-2) = some ⟨r.label,pc-2,none⟩) &&
    preceding b (fun _ => true) [r.label] pc

inductive SourceKind where
  | formal (address : NumberScope.Address)
  | stored (left right : List NumberStores.Write)

structure Receipt where
  input : Read
  via : SourceKind

def resolve (args : List String) (a b : Image) (i n x y : Nat) : Option SourceKind := do
  if let some w := NumberScope.find args a b i n then return .formal w
  let left ← NumberStores.inspect a i n x
  let right ← NumberStores.inspect b i n y
  guard (left.map NumberStores.Write.source = right.map NumberStores.Write.source)
  guard (NumberStores.adjacent a i n x left == NumberStores.adjacent b i n y right)
  return .stored left right

def Resolved (args : List String) (a b : Image) (i n x y : Nat) : SourceKind → Prop
  | .formal w => NumberScope.Valid args a b i n w
  | .stored left right =>
    NumberStores.Valid a i n x left ∧ NumberStores.Valid b i n y right ∧
      left.map NumberStores.Write.source = right.map NumberStores.Write.source ∧
      NumberStores.adjacent a i n x left = NumberStores.adjacent b i n y right

theorem resolved {args a b i n x y src} (ok : resolve args a b i n x y = some src) :
    Resolved args a b i n x y src := by
  unfold resolve at ok
  split at ok
  · cases ok
    exact NumberScope.checked (by assumption)
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨left,l,right,r,eq,kind,rfl⟩ := ok
    exact ⟨NumberStores.checked l,NumberStores.checked r,eq,kind⟩

def Valid (args : List String) (a b : Image) (i : Nat) (t : Point) (q : Receipt) :=
  "numeric-predicates" ∈ args ∧ read t.part = some q.input ∧
    retains a i t.x q.input ∧ retains b i t.y q.input ∧
    Resolved args a b i q.input.slot (t.x-2) (t.y-2) q.via

def identify (args : List String) (a b : Image) (i : Nat) (t : Point) : Option Receipt := do
  guard (args.contains "numeric-predicates")
  let r ← read t.part
  guard (retains a i t.x r && retains b i t.y r)
  let w ← resolve args a b i r.slot (t.x-2) (t.y-2)
  return ⟨r,w⟩

variable {a b : Image} {args : List String} {i pc : Nat} {t : Point}
  {q : Receipt} {r : Read} {H : Type} {initial : Process H} {host : Host H} {s : State H}

theorem checked (ok : identify args a b i t = some q) : Valid args a b i t q := by
  simp [identify,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨rule,r,shape,⟨x,y⟩,w,found,rfl⟩ := ok
  exact ⟨rule,shape,x,y,resolved found⟩

theorem at_read (ok : retains a i pc r) :
    fetch (atIndex a i) (pc-2) = some ⟨r.label,pc-2,none⟩ ∧
      preceding (atIndex a i) (fun _ => true) [r.label] pc := by
  simp only [retains,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.2,ok.2⟩

-- An argument premise is about the initialized formal at every entry.
-- The host must not replace it through a binding, a primitive, an
-- interrupt or an exceptional return. No type is inferred from a name.
def Supplies (a : Image) (host : Host H) (initial : Process H) (i pc : Nat) (q : Receipt) :=
  ∃ domain, Source.Standard a.pool (host.vm i) domain false q.input.test ∧
    match q.via with
    | .formal w => Local.Supplied a host initial i q.input.slot w.key.position domain
    | .stored left _ => NumberStores.Supplies a host i q.input.slot (pc-2) domain left

private theorem inferred {part : Part} (shape : read part = some r)
    (kept : retains a i pc r) :
    Source.infer (atIndex a i) (fun _ => true) pc part = .number (pc-2) r.label r.test := by
  have prior := (at_read kept).2
  unfold read at shape
  split at shape <;> try contradiction
  split at shape <;> try contradiction
  rename_i _ _ loadEq
  cases shape
  simp [Source.infer,loadEq,Source.source,Read.label,word,previous] at prior ⊢
  simp [prior]

-- The existing numeric entry contract on exactly this read implies
-- the new site's requirements. No change in receiver or return trust.
theorem prior_entry {left right x}
    (ok : Valid args a b i t ⟨r,.stored left right⟩) :
    let input : Context.NumberInput :=
      ⟨.slot r.slot (NumberStores.prior a.pool left),false,r.test⟩
    Context.numbers.inspect args a i i t.x t.part = some input ∧
      (Context.numbers.requires args a host s x i input →
        Supplies a host initial i t.x ⟨r,.stored left right⟩) := by
  have previous := NumberStores.entry ok.2.2.2.2.1
  constructor
  · change Context.numeric a i i t.x (Source.infer _ _ _ _) = _
    rw [inferred ok.2.1 ok.2.2.1]
    simp [Context.numeric,Read.label,word,previous]
  · rintro ⟨domain,standard,old⟩
    exact ⟨domain,standard,NumberStores.from_prior (x := x) old⟩

theorem sound (ok : Valid args a b i t q)
    (start : Started a initial) (seen : At a host initial i t.x s)
    (routing : host.router.allow a.pool i = fun _ => true)
    (supplied : Supplies a host initial i t.x q) (search : List String) (log : History) :
    Need search a.pool (host.vm i) s log t.part := by
  obtain ⟨domain,standard,given⟩ := supplied
  apply Source.infer_sound (domain := domain) start seen _ log
  rw [routing,inferred ok.2.1 ok.2.2.1]
  refine ⟨fun _ visit => ?_,standard⟩
  have source := ok.2.2.2.2
  cases h : q.via <;> rw [h] at given source
  · exact NumberScope.slot source.2.1 start given visit
  · exact NumberStores.sound source.1 start visit routing given

end Site.Exec.Stack.NumberEvidence
