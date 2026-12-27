import BodySegments

/-! Primitive dispatch is a contract only for the actual operator, and
    only with nil as RHS for a binary comparison. Calls used to produce
    the receiver are outside this interval. -/
namespace Site.Exec.Pred
open Flow Flow.Machine Predicate

variable {H : Type} {p : Pool} {vm : Runtime H} {u : Unary} {us : List Unary}

def prepare (u : Unary) (s : State H) :=
  if u.binary then {s with stack := Value.nil :: s.stack} else s

def reply (u : Unary) (s : State H) : Except (Result H) (State H) :=
  match s.stack with
  | [] => .error .invalid
  | v :: rest => .ok {s with stack := .bool (u.test v) :: rest}

def Standard (p : Pool) (vm : Runtime H) (u : Unary) :=
  ∀ s : State H, vm.primitive p u.call (prepare u s) = reply u s

def Rules (p : Pool) (vm : Runtime H) (xs : List Unary) :=
  ∀ u ∈ xs, Standard p vm u

def exit (us : List Unary) (s : State H) (log : History) :=
  match s.stack with
  | [] => if us.isEmpty then Batch.live s log else Batch.stop .invalid log
  | v :: rest => Batch.live {s with stack := Predicate.apply us v :: rest} log

private theorem send_call (s : State H) (log : History) (u : Unary) :
    along p vm u.code (.live s log) =
      match vm.primitive p u.call (prepare u s) with
      | .ok t => .live t log
      | .error e => .stop e log := by
  have op : ∀ t, Flow.Machine.advance p vm u.call t =
      (false,applyEffect (vm.primitive p u.call t)) := fun _ => rfl
  have code : along p vm u.code (.live s log) =
      scalar p vm u.call (.live (prepare u s) log) := by cases u <;> rfl
  rw [code]
  simp only [scalar,step,op,record]
  cases vm.primitive p u.call (prepare u s) <;> rfl

theorem evaluated (laws : Rules p vm us) (s : State H) (log : History) :
    along p vm (us.flatMap Unary.code) (.live s log) = exit us s log := by
  induction us generalizing s with
  | nil =>
    cases h : s.stack <;> simp [along,exit,h,Predicate.apply]
    rw [← h]
  | cons u xs ih =>
    have law := laws u List.mem_cons_self s
    have rest := ih (fun a ha => laws a (List.mem_cons_of_mem _ ha))
    rw [List.flatMap_cons]
    unfold along
    rw [List.foldl_append]
    change along p vm _ (along p vm u.code _) = _
    rw [send_call,law]
    cases h : s.stack with
    | nil => simp [reply,exit,h]
    | cons v vs => simp [reply,h,rest,exit,Predicate.apply]

theorem nonempty (us : List Unary) (h : us ≠ []) : us.flatMap Unary.code ≠ [] := by
  cases us with
  | nil => contradiction
  | cons u _ => cases u <;> simp [Unary.code,Unary.binary]

theorem exact_value {xs ys : List Unary} (left : Rules p vm xs) (right : Rules p vm ys)
    (same : ∀ v, Predicate.apply xs v = Predicate.apply ys v) (lx : xs ≠ []) (ry : ys ≠ [])
    (s : State H) (log : History) :
    along p vm (xs.flatMap Unary.code) (.live s log) =
      along p vm (ys.flatMap Unary.code) (.live s log) := by
  rw [evaluated left,evaluated right]
  cases h : s.stack <;> simp [exit,h,lx,ry,same]

theorem ignored (laws : Rules p vm us) (s : State H) (log : History) :
    along p vm (words us .discard) (.live s log) = scalar p vm (plain "pop") (.live s log) := by
  simp only [words,Use.last,along,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change scalar p vm _ (along p vm _ _) = _
  rw [evaluated laws]
  cases h : s.stack with
  | nil =>
    cases us <;> simp [exit,scalar,step,advance,plain,h,record]
  | cons => simp [exit,scalar,step,advance,plain,h,record]

end Site.Exec.Pred
