import NumberEvidence
import BranchEntry
import BodyFile

/-! Reuse the existing complete image checker for proposal search. Its
    internal names are not permissions. Recheck every law against the
    original policy or a fresh two-sided receipt. The additional route
    cannot use poll projection, even in a mixed comparison. -/
namespace Site.Exec.Stack.NumberAdmission
open Flow Flow.Machine Origin

def enabled (m : Nat) (args : List String) :=
  (m == 128 || m == 4096) && args.contains "numeric-predicates"

private def candidate (p : Pool) (x : Body) (j : Nat) : Option String := do
  let l := (← x.code[j]?).label
  guard (l.opcode == "getlocal_WC_0" && x.code[j+1]?.map Op.label == some (plain "putobject_INT2FIX_0_"))
  let cmp := (← x.code[j+2]?).label
  guard ([Test.zero,.positive,.negative].any fun t => cmp == send t.op 1)
  return "number:" ++ (← producer p x l)

-- Used only to enumerate and validate candidate instruction templates.
-- Do not send the hints back as grants or enter them in the IBF cache.
def search (args : List String) (a b : Image) : List String := Id.run do
  unless args.contains "numeric-predicates" do return args
  let mut extra := []
  for (x,y) in a.bodies.zip b.bodies do
    if x = y then continue
    for j in [:x.code.size] do
      if let some term := candidate a.pool x j then
        unless args.contains term || extra.contains term do extra := term :: extra
  return args ++ extra

def ordinary (args : List String) (a : Image) (i : Nat) (t : Point) :=
  match t.part with
  | .law _ r .. => authorized args a.pool (atIndex a i) r
  | _ => true

def covered (args : List String) (a b : Image) (maps : Maps) :=
  (List.range a.bodies.size).all fun i =>
    (maps i).all fun t =>
      ordinary args a i t || (NumberEvidence.identify args a b i t).isSome

def accept (m : Nat) (args : List String) (a b : Image) :=
  let hints := search args a b
  let maps := plans m hints a b
  (enabled m args && hints != args) && check m hints a b &&
    Compatibility.approved hints a maps && covered args a b maps

def evaluate (m : Nat) (args : List String) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if accept m args a b then
    return some ((a.bodies.zip b.bodies).filter (fun (x,y) => decide (x ≠ y))).size
  return none

def verify (m : Nat) (args : List String) (left right : IBF.Input) :=
  evaluate m args (readPair args left right)

def dispatch (m : Nat) (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let ordinary := Elision.dispatch m args prior left right
  if enabled m args then
    match ordinary.1 with
    | .ok none =>
      let (inputs,next) := Batch.inputs args ordinary.2 left right
      (evaluate m args inputs,some next)
    | _ => ordinary
  else ordinary

variable {m n i : Nat} {args : List String} {a b : Image} {t : Point}
  {left right : IBF.Input} {prior : Option Batch.Saved}
  {H : Type} {host : Host H} {initial : Process H}

theorem dispatch_sound (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    (Elision.dispatch m args prior left right).1 = .ok (some n) ∨
      verify m args left right = .ok (some n) := by
  unfold dispatch at ok
  dsimp only at ok
  split at ok
  · split at ok
    · right
      simpa only [Batch.inputs_eq,verify] using ok
    · exact .inl ok
  · exact .inl ok

theorem decoded (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b := by
  cases h : readPair args left right <;>
    simp [verify,evaluate,h,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  split at ok
  · exact ⟨a,b,rfl,by assumption⟩
  · cases ok

theorem linked (ok : accept m args a b) :
    LinkedImage m (search args a b) a b (plans m (search args a b) a b) := by
  have pass := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).2
  obtain ⟨h,rows⟩ := checked pass
  exact linked_certificates (evidence h) rows

-- No term may apply at another point just because proposal search
-- found another syntactically admissible read of the same name.
def Justified (args : List String) (a b : Image) (maps : Maps) :=
  ∀ ⦃i t⦄, t ∈ maps i → ordinary args a i t = false →
    ∃ q, NumberEvidence.identify args a b i t = some q ∧
      NumberEvidence.Valid args a b i t q

theorem justified {maps : Maps} (all : covered args a b maps)
    (bound : ∀ ⦃i t⦄, t ∈ maps i → i < a.bodies.size) :
    Justified args a b maps := by
  intro i t mem other
  have found := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr (bound mem))) t mem
  simp only [other,Bool.false_or,Option.isSome_iff_exists] at found
  obtain ⟨q,h⟩ := found
  exact ⟨q,h,NumberEvidence.checked h⟩

theorem required (ok : accept m args a b) (mem : t ∈ plans m (search args a b) a b i)
    (other : ordinary args a i t = false) :
    ∃ q, NumberEvidence.identify args a b i t = some q ∧
      NumberEvidence.Valid args a b i t q := by
  refine justified (Bool.and_eq_true_iff.mp ok).2 ?_ mem other
  intro j u member
  apply Classical.byContradiction
  intro miss
  have miss' : b.bodies.size ≤ j := (linked ok).size ▸ Nat.le_of_not_lt miss
  simp [plans,atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt miss),
    Array.getElem?_eq_none miss',selected] at member

-- All previously authorized sites still owe their full runtime law.
-- At a new site it suffices to supply the indicated argument or return
-- properties and the numeric protocol, never an equivalence of snippets.
def Inputs (args : List String) (a b : Image) (maps : Maps) (host : Host H)
    (initial : Process H) :=
  ∀ i, ∀ t ∈ maps i,
    if ordinary args a i t then
      ∀ s, At a host initial i t.x s → ∀ log,
        Need (search args a b) a.pool (host.vm i) s log t.part ∧
        localOnly (host.router.allow a.pool i) t.part
    else ∀ q, NumberEvidence.identify args a b i t = some q →
      host.router.allow a.pool i = (fun _ => true) ∧ NumberEvidence.Supplies a host initial i t.x q

-- The same runtime facts apply after an earlier change to the log.
-- Use a real visit for the state, and supply the law for any history.
theorem demands_of_justified {maps : Maps} (ok : Justified args a b maps) (start : Started a initial)
    (facts : Inputs args a b maps host initial) :
    Elision.Demands (search args a b) a maps host initial := by
  intro i t mem s seen log
  have h := facts i t mem
  split at h
  · exact h s seen log
  · rename_i miss
    obtain ⟨q,found,ready⟩ := ok mem (Bool.eq_false_iff.mpr miss)
    obtain ⟨routing,supplied⟩ := h q found
    exact ⟨NumberEvidence.sound ready start seen routing supplied _ log,
      by rw [routing]; exact unrestricted _⟩

theorem conditions_of_justified {maps : Maps} (ok : Justified args a b maps) (start : Started a initial)
    (facts : Inputs args a b maps host initial) :
    Conditions (search args a b) a maps host initial := by
  intro n i rest pc s log reached t mem eq
  subst pc
  exact demands_of_justified ok start facts i t mem s ⟨n,rest,log,reached⟩ log

theorem conditions (ok : accept m args a b) (start : Started a initial)
    (facts : Inputs args a b (plans m (search args a b) a b) host initial) :
    Conditions (search args a b) a (plans m (search args a b) a b) host initial :=
  conditions_of_justified (fun _ _ => required ok) start facts

theorem run_linked {x y : Nat} {s : State H} {maps : Maps}
    (link : LinkedImage m args a b maps)
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (laws : Started a (start i x s) → Conditions args a (obligations maps) host (start i x s)) :
    Agreement a b host (start i x s) (start i y s) := by
  apply agreement_of_obligations link
  · refine ⟨.nil,.pc ?_⟩
    rcases first with ⟨rfl,rfl⟩ | option
    · exact (link.bodies i).entry
    · exact (link.bodies i).optional.2 _ option
  · apply laws
    refine ⟨i,x,s,rfl,?_⟩
    rcases first with ⟨rfl,rfl⟩ | mem
    · simp [Origin.entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

theorem binary (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Inputs args a b (plans m (search args a b) a b) host (start i x s) →
        Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,h,pass⟩ := decoded ok
  refine ⟨a,b,h,pass,?_⟩
  intro H host i x y s first facts
  exact run_linked (linked pass) first (fun init => (conditions pass init facts).restrict)

-- The development inventory may give the earlier (sometimes stronger)
-- entry conditions as well. Analyze the exact plans that passed this
-- check. In particular the unextended verifier need not have succeeded.
theorem entry {α} (f : Context.Scheme α) (ok : accept m args a b)
    {x y : Nat} {s : State H} {cs : List (Context.Claim α)}
    (row : f.gather (search args a b) a (plans m (search args a b) a b) i = some cs)
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a host) (given : f.Holds (search args a b) a host s x cs) :
    Agreement a b host (start i x s) (start i y s) :=
  run_linked (linked ok) first (fun init => (f.conditions row init calls given).restrict)

theorem file {α} (f : Context.Scheme α) (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b ∧
      ∀ rows, f.inventory (search args a b) a (plans m (search args a b) a b) = some rows →
        rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
        ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
          ∀ {H : Type} (host : Host H) (x y : Nat) (s : State H),
            ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
            Scope.Opaque a host → f.Holds (search args a b) a host s x cs →
            Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,h,pass⟩ := decoded ok
  refine ⟨a,b,h,pass,?_⟩
  intro rows checked
  obtain ⟨size,gather⟩ := f.indexed checked
  refine ⟨size,size.trans (linked pass).size,?_⟩
  intro i bound
  have row := List.getElem?_eq_getElem (l := rows) (i := i) (by omega)
  refine ⟨_,row,?_⟩
  intro H host x y s first calls given
  exact entry f pass ((gather i bound).trans row) first calls given

end Site.Exec.Stack.NumberAdmission
