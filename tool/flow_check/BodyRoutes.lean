import BodyArguments

/-! Verify all explicitly routed calls, including recursive ones.
    No unfolding bound or fixed number of visits is needed. Lookup
    still belongs to the host. It must select the indicated body if
    it resolves, and the proof checks the arguments at that call. -/
namespace Site.Exec.Stack.Routes
open Flow Flow.Machine Origin Source Arithmetic Fields Arguments

abbrev Target := Nat → Label → Option Nat

def Determines {H : Type} (a : Image) (host : Host H) (target : Target) :=
  ∀ i l receiver world j,
    host.router.lookup a.pool i l receiver world = some j → target i l = some j

def arity (l : Label) :=
  match l.operands with
  | .call _ _ argc _ :: _ => argc
  | _ => 0

-- The selected prefix is always validated with 'preceding'. Never
-- infer an argument from an instruction which can be bypassed.
def trace (b : Body) (allow : Label → Bool) (kind : Operator) : Nat → Nat → List Label
  | 0,_ => []
  | fuel+1,pc =>
    if entry b pc || resumeAt b allow pc then []
    else match Local.before b pc with
      | none => []
      | some op =>
        if !allow op.label || op.dest.isSome then []
        else if op.label.opcode == "putself" then [op.label]
        else if (transfer kind [] op.label [true,true]).isSome then
          op.label :: trace b allow kind fuel op.pc
        else []

def arguments (b : Body) (allow : Label → Bool) (kind : Operator) (ns : List Nat)
    (op : Op) : Option Bits := do
  let ls := trace b allow kind b.code.size op.pc
  guard (preceding b allow ls op.pc)
  analyze kind ns ls

def supplied (b : Body) (n argc : Nat) (bits : Bits) :=
  match Local.ordinal (signature b) n with
  | none => false
  | some j => j < argc && bits[argc-1-j]? == some true

def call (a : Image) (w : Layout) (allow : Captured.Allow) (kind : Operator)
    (target : Target) (i : Nat) (op : Op) :=
  match target i op.label, arguments (atIndex a i) (allow i) kind (w.view i).here op with
  | some j,some bits =>
    w.scope.contains j && (w.view i).outer.isEmpty && (w.view j).outer.isEmpty &&
      (w.view j).here.all fun n => supplied (atIndex a j) n (arity op.label) bits
  | _,_ => false

def check (a : Image) (w : Layout) (allow : Captured.Allow) (kind : Operator) (target : Target) :=
  w.scope.all fun i => (atIndex a i).code.toList.all fun op =>
    allow i op.label || call a w allow kind target i op

variable {H : Type} {a : Image} {host : Host H} {initial : Process H} {parent : Parent H}
  {w : Layout} {kind : Operator} {target : Target} {i n pc : Nat} {s : State H}
  {l : Label} {q : Request H} {bits : Bits}

private theorem prepared (known : Determines a host target)
    (made : prepare host.router a.pool (signatures a) i l s = some q) :
    target i l = some q.target ∧ arity l ≤ s.stack.length ∧
      Local.values l s = (s.stack.take (arity l)).reverse := by
  unfold prepare at made
  split at made
  · simp [Option.bind_eq_some_iff,guard] at made
    obtain ⟨_,h⟩ := made
    split at h
    · rename_i recv rest found
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨j,look,k,ls,world,_,rfl⟩ := h
      refine ⟨known _ _ _ _ _ look,?_,rfl⟩
      apply Nat.le_of_not_lt
      intro small
      simp only [arity] at small
      rw [List.drop_eq_nil_of_le (Nat.le_of_lt small)] at found
      contradiction
    · contradiction
  · contradiction

private theorem slot (typed : Shape bits s.stack)
    (form : supplied (atIndex a q.target) n (arity l) bits)
    (length : arity l ≤ s.stack.length)
    (values : Local.values l s = (s.stack.take (arity l)).reverse)
    (made : prepare host.router a.pool (signatures a) i l s = some q) :
    Slot integers q.callee n := by
  unfold supplied at form
  split at form
  · contradiction
  rename_i j lead
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at form
  obtain ⟨v,read,num⟩ := at_bit typed form.2
  have bound := (Local.supplied_args made).2
  have arg := Local.method_slot lead bound
  have lt : j < (s.stack.take (arity l)).length := by
    rw [List.length_take_of_le length]
    exact form.1
  rw [values,List.getElem?_reverse lt,List.length_take_of_le length,
    List.getElem?_take_of_lt (by omega : arity l-1-j < arity l)] at arg
  exact ⟨v,arg.trans read,num⟩

theorem calls (init : Started a initial)
    (cert : check a w (host.router.allow a.pool) kind target)
    (facts : RuntimeFacts a host parent) (ops : Operators a host kind)
    (known : Determines a host target) : Calls a host initial w parent := by
  intro j x t op req seen found route live made
  have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp cert j live.1) op mem
  obtain ⟨hasTarget,len,values⟩ := prepared known made
  simp only [route,Bool.false_or,call,hasTarget] at ok
  split at ok
  · rename_i dst tags forced computed
    simp at forced
    subst dst
    simp [arguments,guard,Option.bind_eq_some_iff] at computed
    have pos : op.pc = x := by simpa using Array.find?_some found
    have hist := past init (show At a host initial j op.pc t from pos.symm ▸ seen) computed.1
    have typed := shape facts ops live.2.1 hist computed.2
    simp only [Bool.and_eq_true,List.isEmpty_iff,List.contains_iff_mem,List.all_eq_true] at ok
    constructor
    · refine ⟨ok.1.1.1,fun n member => slot typed (ok.2 n member) len values made,?_⟩
      simp [ok.1.2]
    · intro _ _
      refine ⟨live.1,?_,?_⟩
      · intro n member
        obtain ⟨v,read,num⟩ := live.2.1 n member
        have eq := (Local.supplied_args made).1
        exact ⟨v,(congrArg (·[n]?) eq).trans read,num⟩
      · simp [ok.1.1.2]
  · contradiction

def checked (a : Image) (maps : Maps) (w : Layout) (allow : Captured.Allow)
    (kind : Operator) (target : Target) :=
  Captured.check a maps allow w && check a w allow kind target

-- The result contains no assumption about a run, a path, or the type
-- of a value inside a call. The static constraints supply all three.
theorem binary {left right : IBF.Input} {m count : Nat} {args : List String}
    (ok : verify m args left right = .ok (some count)) :
    ∃ a b, Site.readFor args left = .ok (some a) ∧ Site.readFor args right = .ok (some b) ∧
      ∀ {H : Type} (host : Host H) (parent : Parent H) (w : Layout) (kind : Operator) (target : Target),
        checked a (plans m args a b) w (host.router.allow a.pool) kind target →
        RuntimeFacts a host parent → Operators a host kind → Determines a host target →
        ∀ i x y (s : State H),
          ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
          Fields.Valid w parent i s → Agreement a b host (start i x s) (start i y s) := by
  obtain ⟨a,b,l,r,proof⟩ := Captured.binary ok
  refine ⟨a,b,l,r,?_⟩
  intro H host parent w kind target cert runtime ops lookup i x y s ent input
  obtain ⟨bodies,sends⟩ := Bool.and_eq_true_iff.mp cert
  apply proof host parent w bodies runtime i x y s ent input
  apply calls _ sends runtime ops lookup
  refine ⟨i,x,s,rfl,?_⟩
  rcases ent with ⟨rfl,rfl⟩ | mem
  · simp [entry]
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))

end Site.Exec.Stack.Routes
