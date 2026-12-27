import DecisionJoint

/-! A path can consume its original receiver in the test. It may
    restore exactly that receiver if the replay contract applies.
    The rest of the operand stack and the complete post-state of
    the first evaluation must still be present at that point. -/
namespace Site.Exec.Decision
open Flow Flow.Machine Stack Jumps Elision

def Path.replayAt (left : Bool) (path : Path) : Option Nat :=
  path.again.bind fun (side,k) => if side == left then some k else none

def landing (a : Body) (g : Input) (token : Token) (dest : Option Nat) (z : Spot) : Option Spot :=
  match dest with
  | none => some z
  | some k =>
    if g.repeated.isSome && token != .nil && z.stack.isEmpty &&
        straight a (active a k) k z.pc g.extra then
      some ⟨k,[token]⟩
    else none

def Path.run (a : Body) (g : Input) (left : Bool) (pc : Nat) (path : Path) :=
  (follow (path.side left) ⟨pc,[path.input]⟩).bind (landing a g path.input (path.replayAt left))

variable {H : Type} {a : Image} {f : Nat} {host : Host H} {ma : Masks}
  {l : List (Saved H)} {s : State H} {w : Value} {log : History} {g : Input}

theorem restore_side {z out : Spot} {dest : Option Nat} {token : Token}
    (ha : Choice.LocalPath a host ma f l)
    (replay : Replays g a.pool (host.vm f) s w log) (which : token = classify w)
    (allow : g.extra.all (fun op => host.router.allow a.pool f op && visible op))
    (ok : landing (atIndex a f) g token dest z = some out) :
    ∃ n, walk (projected a host ma) n (realize f l s w log z) =
      realize f l s w log out := by
  cases dest with
  | none =>
    cases ok
    exact ⟨0,rfl⟩
  | some k =>
    simp only [landing] at ok
    split at ok
    · rename_i checked
      cases ok
      simp only [Bool.and_eq_true,List.isEmpty_iff,bne_iff_ne] at checked
      obtain ⟨⟨⟨someRead,notNil⟩,empty⟩,code⟩ := checked
      obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp someRead
      have back := replay q hit (by intro e; subst w; exact notNil which)
      have actual : along a.pool (host.vm f) g.extra (.live s log) =
          .live (put s w) log := by simpa [Input.extra,hit] using back
      obtain ⟨n,_,steps⟩ := following a.pool (service host f) code allow s log
      have run := steps.embed ha
      change walk _ n (here f l z.pc s log) = Process.mk f l
        (resume _ _ (along a.pool (host.vm f) _ _)) at run
      rw [actual] at run
      refine ⟨n,?_⟩
      simp only [realize,build,empty,which,restore]
      exact run
    · contradiction

end Site.Exec.Decision
