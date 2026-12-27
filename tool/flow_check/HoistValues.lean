import HoistContract

/-! Compose independent loads in evaluation order. Slot availability
    and literal resolution suffice for the VM operations. The caller
    supplies totality only for external fields and method calls. -/
namespace Site.Exec.Hoist
open Flow Flow.Machine Stack

variable {H : Type} {p : Pool} {vm : Runtime H} {s t : State H}
  {k : Item} {v : Value} {ks : List Item} {vs : List Value} {source : Source}

theorem Item.Has.stack (ok : k.Has p vm s v) (xs : List Value) :
    k.Has p vm {s with stack := xs} v := by
  cases k <;> exact ok

private theorem available (ok : k.Initial p vm)
    (slot : ∀ n, k = .slot n → s.locals[n]?.isSome) : ∃ v, k.Has p vm s v := by
  cases k with
  | slot n => exact Option.isSome_iff_exists.mp (slot n rfl)
  | receiver | nil | zero | one => exact ⟨_,rfl⟩
  | literal => exact Option.isSome_iff_exists.mp ok
  | getter | field => exact ok s

theorem Source.initialized (ok : source.Initial p vm)
    (slots : ∀ n ∈ source.slots, s.locals[n]?.isSome) : ∃ vs, source.Has p vm s vs := by
  have slot : ∀ n, Item.slot n ∈ source.items → s.locals[n]?.isSome := by
    intro n mem
    apply slots
    unfold Source.slots
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  unfold Source.Has
  unfold Source.Initial at ok
  generalize source.items = items at slot ok ⊢
  induction items with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨w,one⟩ := available (s := s) (ok x List.mem_cons_self)
      (fun n h => slot n (List.mem_cons.mpr (.inl h.symm)))
    obtain ⟨ws,more⟩ := ih (fun i mem => slot i (List.mem_cons_of_mem _ mem))
      (fun i mem => ok i (List.mem_cons_of_mem _ mem))
    exact ⟨ws ++ [w],.cons one more⟩

theorem Values.map (ok : Values p vm s ks vs)
    (keep : ∀ x ∈ ks, ∀ v, x.Has p vm s v → x.Has p vm t v) : Values p vm t ks vs := by
  induction ok with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons (keep _ List.mem_cons_self _ one)
      (ih fun i m => keep i (List.mem_cons_of_mem _ m))

theorem Source.Has.stack (ok : source.Has p vm s vs) (xs : List Value) :
    source.Has p vm {s with stack := xs} vs :=
  Values.map ok (fun _ _ _ current => current.stack _)

theorem Item.Has.read (ok : k.Has p vm s v) (e : Nat) (log : History) :
    along p vm (k.code e) (.live s log) = .live (put s v) log := by
  cases k with
  | receiver | nil | zero | one =>
    simp only [Item.Has] at ok
    subst v
    rfl
  | slot j =>
    change s.locals[j]? = some v at ok
    simp [Item.code,along,scalar,step,Machine.advance,localSlot,word,record,put,ok,show ¬ j+3 < 3 by omega]
  | literal i =>
    change Flow.Machine.literal p i = some v at ok
    simp [Item.code,along,scalar,step,Machine.advance,word,record,put,ok]
  | getter | field => exact ok e s.stack log

theorem Values.read (ok : Values p vm s ks vs) (e : Nat) (log : History) (tail : List Value) :
    along p vm (loads e ks) (.live {s with stack := tail} log) =
      .live {s with stack := vs ++ tail} log := by
  induction ok generalizing e tail with
  | nil => rfl
  | @cons x w more vals one _ ih =>
    have first := (one.stack tail).read e log
    simp only [loads,along,List.foldl_append] at first ⊢
    rw [first]
    simpa [along,put] using ih 0 (w :: tail)

theorem Source.Has.read (ok : source.Has p vm s vs) (e : Nat) (log : History) :
    along p vm (source.code e) (.live s log) =
      .live {s with stack := vs ++ s.stack} log := Values.read ok e log _

end Site.Exec.Hoist
