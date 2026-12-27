import experiments.FrameVisits

#print axioms FrameVisits.conditions
#print axioms FrameVisits.agreement
#print axioms FrameVisits.binary

open Site.Exec Site.Exec.Stack
open Flow.Machine

-- Even identical failures and an exhausted traversal are not evidence
-- for a valid run of an image with no such frame.
private def vm : Runtime Unit := ⟨fun _ _ _ => .error .invalid,fun s => .ok s⟩
private def host : Host Unit := ⟨fun _ => vm,fun _ _ _ => .error,fun _ v _ => v,
  fun _ v s => .ok (.raised v s),fun _ _ _ _ => (),fun _ _ _ s _ => (s.locals,())⟩
private def s : State Unit := ⟨[],#[],.nil,()⟩
private def bad := FrameVisits.check [] ⟨#[],#[]⟩ (fun _ => []) host

#guard !bad 0 (start 0 0 s)
#guard !bad 40 (start 0 0 s)
#guard !bad 40 ⟨0,[],⟨.done .invalid,[]⟩⟩
#guard bad 0 ⟨0,[],⟨.done (.returned .nil s),[]⟩⟩
#guard bad 0 ⟨0,[],⟨.done (.raised (.ref 1) s),[]⟩⟩
