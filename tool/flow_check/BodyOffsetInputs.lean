import BodyOffsets
import BodyPrepared

/-! Translate array-index into per-entry obligations. Use the normal
    provenance analysis for a local. Only a successful final producer
    needs to supply an Array. For implicit self retain the full entry
    when projecting dependencies across method invocations. -/
namespace Site.Exec.Stack.Indexing
open Flow Flow.Machine Origin

inductive Input where
  | subject (root pc : Nat)
  | source (data : Prepared.Source)
  deriving DecidableEq

def inspect (a : Image) (root i pc : Nat) (r : Reads.Receiver) : Option Input :=
  match r.calls.getLast? with
  | some l => some (.source (.operation l))
  | none =>
    if r.base.first = plain "putself" r.base.first.event then some (.subject root pc)
    else if (Reads.capture? r.base.first).isSome || r.base.first.opcode == "getclassvariable" then
      some (.source (.operation r.base.first))
    else (Prepared.describe a root i pc r.base.first).map Input.source

variable {H : Type} {a : Image} {host : Host H} {s t : State H}
  {root i pc x : Nat} {log hist : History} {p : Pool} {vm : Runtime H}

def Input.Holds (a : Image) (host : Host H) (s : State H) (x i : Nat) (prop : Value → Prop) : Input → Prop
  | .subject owner site => ∀ x t, At a host (start owner x s) i site t → prop t.self
  | .source data => data.Holds a host s x i prop

private theorem succeeded {l : Label} (ok : scalar p vm l (.live s log) = .live t hist) :
    ∃ k, (step p vm l s).2 = .take k t := by
  simp only [scalar] at ok
  split at ok
  · cases ok
    exact ⟨_,by assumption⟩
  · contradiction

private theorem output {prop : Value → Prop} {v : Value} {l : Label} {ls : List Label}
    (has : Binding.Output p vm prop l)
    (ok : along p vm (ls ++ [l]) (.live t log) = .live (put t v) log) : prop v := by
  have eq : scalar p vm l (along p vm ls (.live t log)) = .live (put t v) log := by
    simpa [along] using ok
  cases h : along p vm ls (.live t log) with
  | stop => rw [h] at eq; contradiction
  | live u hist =>
    rw [h] at eq
    obtain ⟨k,done⟩ := succeeded eq
    obtain ⟨w,_,stack,hv⟩ := has _ _ _ done
    exact (List.cons.inj stack).1.symm ▸ hv

theorem typed {r : Reads.Receiver} {d : Input} {prop : Value → Prop}
    (found : inspect a root i pc r = some d) (init : Started a (start root x s))
    (seen : At a host (start root x s) i pc t) (calls : Scope.Opaque a host)
    (supplied : d.Holds a host s x i prop)
    (v : Value) (ok : Site.run (scalar a.pool (host.vm i)) r.first (.live t log) = .live (put t v) log) :
    prop v := by
  have done : along a.pool (host.vm i) (r.base.first :: r.calls) (.live t log) = .live (put t v) log := by
    simpa [Site.run,along,Reads.Receiver.first] using ok
  unfold inspect at found
  split at found
  · rename_i l last
    cases found
    obtain ⟨pre,h⟩ := List.getLast?_eq_some_iff.mp last
    rw [h] at done
    exact output (ls := r.base.first :: pre) supplied done
  · rename_i empty
    simp at empty
    rw [empty] at done
    split at found
    · rename_i self
      cases found
      rw [self] at done
      cases done
      exact supplied _ _ seen
    · split at found
      · cases found
        exact output (ls := []) supplied done
      · simp only [Option.map_eq_some_iff] at found
        obtain ⟨w,src,rfl⟩ := found
        obtain ⟨k,go⟩ := succeeded (l := r.base.first) (s := t) (log := log) done
        obtain ⟨u,_,h,hv⟩ := Prepared.produces (property := prop) src init seen calls supplied go
        exact (List.cons.inj h).1.symm ▸ hv

structure Demand where
  input : Input
  change : Offsets.Change
  deriving DecidableEq

def scheme : Context.Scheme Demand where
  inspect args a root i pc
    | .law _ (.offset q) _ _ => do
      guard (q.valid args a.pool (atIndex a i))
      return ⟨← inspect a root i pc q.receiver,q⟩
    | _ => none
  requires args a host s x i r :=
    Replay.Frame.Laws args a.pool (atIndex a i) (host.vm i) ∧
      ∃ d : Protocol a.pool (host.vm i), r.input.Holds a host s x i d.eligible
  sound := by
    intro H args a root i pc part r host s t x check init seen calls req log
    split at check
    · simp [guard,Option.bind_eq_some_iff] at check
      obtain ⟨ok,u,found,rfl⟩ := check
      obtain ⟨read,d,source⟩ := req
      exact observed d read ok (typed found init seen calls source)
    · contradiction

end Site.Exec.Stack.Indexing
