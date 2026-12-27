import BodyMoved
import BodyStringSources
import BodyDuplicate

/-! An expression, then a literal, then optionally a local read. On
    interpolation the expression instead runs above an empty literal.
    Keep the new stack value private and derive both final byte sequences. -/
namespace Site.Exec.Stack.Trailing
open Flow Flow.Machine Operands

variable {H : Type} {p : Pool} {vm : Runtime H} {d : Text.Strings H}
  {s : State H} {l : Label} {xs : Array Label} {tail : Option Label}

def blankOp (xs : Array Label) :=
  word "putobject" (atoms.size-1) ((xs[0]?.map Label.event).getD 0)

def blankValue (p : Pool) (xs : Array Label) : Option Value := do
  let (v,[]) ← Text.constant p (blankOp xs) | none
  return v

def read (slot event : Nat) := word "getlocal_WC_0" (slot+3) event

def last (xs : Array Label) : Option Label → Option (Option Nat)
  | none => some none
  | some ⟨"getlocal_WC_0",_,[.word (n+3)]⟩ =>
    if xs.toList.all (Local.unwritten n) then some (some n) else none
  | _ => none

-- The last argument is read only after the first concatenation. The
-- temporary cannot be visible through locals or escape into the world.
def Later (d : Text.Strings H) (s : State H) : Option Label → Prop
  | none => True
  | some q => ∃ n e, q = read n e ∧ Local.Has (Strings.Ordinary d) s n ∧ Text.Temporary d

private theorem slot {n e : Nat} {v : Value} (get : s.locals[n]? = some v)
    (vs : List Value) (log : History) :
    scalar p vm (read n e) (.live (Text.view s vs) log) =
      .live (Text.view s (vs ++ [v])) log := by
  simp [scalar,step,read,word,Flow.Machine.advance,localSlot,Text.view,record,get,show ¬ n+3 < 3 by omega]

private theorem completed {u v w z w' : Value} {a b : Bytes} (rules : Text.Protocol d p vm)
    (more : Later d s tail) (empty : d.read s.world u = some [])
    (first : d.read s.world v = some a) (second : d.read s.world w = some b)
    (look : d.read s.world z = some a) (copied : d.read s.world w' = some b)
    (log : History) :
    let x := Batch.live (put (put s v) w) log
    let endWith := Text.Final d p vm s log
    let arg := Batch.live (put (put (put s u) z) w') log
    match tail with
    | none => endWith (send "+" 1) x [a,b] ∧ endWith (word "concatstrings" 3) arg [[],a,b]
    | some q =>
      let tmp := scalar p vm (send "+" 1) x
      Text.Holds d s log [a,b] x ∧ Text.Holds d s log [a ++ b] tmp ∧
        Text.Holds d s log [[],a,b] arg ∧ ∃ c,
        endWith (send "+" 1) (scalar p vm q tmp) [a ++ b,c] ∧
          Text.Holds d s log [[],a,b,c] (scalar p vm q arg) ∧
          endWith (word "concatstrings" 4) (Text.asString p vm (scalar p vm q arg)) [[],a,b,c] := by
  dsimp only
  have add := Text.addition rules first second log
  have mapping : [u,z,w'].mapM (d.read s.world) = some [[],a,b] := by
    simp [List.mapM_cons,empty,look,copied]
  cases tail with
  | none => exact ⟨add,Text.concatenation rules mapping log⟩
  | some q =>
    obtain ⟨n,e,rfl,⟨r,get,typed⟩,temporary⟩ := more
    obtain ⟨c,bytes⟩ := Option.isSome_iff_exists.mp (typed s.world)
    obtain ⟨tmp,alloc,contents⟩ := temporary s v w a b first second
    have allocates : scalar p vm (send "+" 1) (.live (put (put s v) w) log) =
        .live (Text.view s [tmp]) log := by
      rw [add.2]
      simp [Text.output,alloc,Text.view,put]
    dsimp only
    rw [allocates,slot get [tmp]]
    have later := slot (p := p) (vm := vm) (e := e) get [u,z,w'] log
    change scalar p vm (read n e) (.live (put (put (put s u) z) w') log) =
      .live (put (put (put (put s u) z) w') r) log at later
    rw [later]
    refine ⟨add.1,⟨[tmp],by simp [List.mapM_cons,contents],rfl⟩,
      ⟨[u,z,w'],mapping,rfl⟩,c,Text.addition rules contents bytes log,
      ⟨[u,z,w',r],by simp [List.mapM_cons,empty,look,copied,bytes],rfl⟩,?_⟩
    obtain ⟨copy,convertedRead,convert⟩ := Text.prepared (s := put (put (put s u) z) w') rules bytes log
    change d.read s.world copy = some c at convertedRead
    rw [convert]
    exact Text.concatenation (values := [u,z,w',copy]) (s := s) rules
      (by simp [List.mapM_cons,empty,look,copied,convertedRead]) log

-- A frozen suffix and a private copy have the same bytes. Their
-- identities need not agree, even transiently.
def copy (d : Text.Strings H) (p : Pool) (vm : Runtime H) (l : Label) :=
  l.opcode = "dupstring" → Duplicate.Private d p vm l

def check (p : Pool) (xs : Array Label) (l : Label) : Option Strings.Source := do
  guard (["putobject","dupstring"].contains l.opcode && (Text.constant p (literalPart l)).isSome)
  guard ((blankValue p xs).isSome && (height xs.toList.reverse == some 1))
  Strings.identify xs.toList.reverse

private theorem suffix {v : Value} {b : Bytes} (rules : Strings.Standard d p vm)
    (valid : ["putobject","dupstring"].contains l.opcode)
    (found : Text.constant p (literalPart l) = some (v,b)) (cp : copy d p vm l)
    (s : State H) (log : History) :
    Text.literal p l b ∧ ∃ w, d.read s.world w = some b ∧
      scalar p vm l (.live s log) = .live (put s w) log := by
  obtain ⟨syntaxOk,_,push⟩ := Text.push_literal (H := H) found
  obtain ⟨op,e,ls⟩ := l
  simp at valid
  rcases valid with rfl | rfl
  · exact ⟨syntaxOk,v,rules.constants _ _ _ found _,push vm s log⟩
  · obtain ⟨u,dup,read⟩ := cp rfl _ _ found s
    refine ⟨syntaxOk,u,read _,?_⟩
    have basic : Flow.Machine.advance p vm ⟨"dupstring",e,ls⟩ s =
        (false,applyEffect (vm.primitive p ⟨"dupstring",e,ls⟩ s)) := rfl
    simp only [scalar,step,basic,dup]
    rfl

theorem established {src : Strings.Source} (rules : Strings.Standard d p vm)
    (cert : check p xs l = some src)
    (given : Strings.Supplies d p vm s src) (cp : copy d p vm l)
    (ops : Moved.Allowed p vm xs)
    (more : ∀ t, Evaluation p vm (Moved.empty s) xs.toList.reverse t →
      Later d {t with stack := s.stack} tail) (log : History) :
    Text.trail p vm xs l tail (.live s log) := by
  simp [check,guard,Option.bind_eq_some_iff] at cert
  obtain ⟨⟨valid,ok⟩,⟨zero,size⟩,producer⟩ := cert
  obtain ⟨⟨w',b⟩,found⟩ := Option.ne_none_iff_exists.mp ok
  have found := found.symm
  obtain ⟨u,blank⟩ := Option.isSome_iff_exists.mp zero
  have isBlank : Text.constant p (blankOp xs) = some (u,[]) := by
    unfold blankValue at blank
    cases h : Text.constant p (blankOp xs) with
    | none => rw [h] at blank; contradiction
    | some pair =>
      obtain ⟨z,bytes⟩ := pair
      rw [h] at blank
      cases bytes
      · change some z = some u at blank
        cases blank
        rfl
      · contradiction
  have push : Site.run (scalar p vm) #[blankOp xs] (.live s log) =
      .live (put s u) log := (Text.push_literal isBlank).2.2 _ _ _
  unfold Text.trail
  dsimp only
  have shape : Text.under xs = #[blankOp xs] ++ Moved.clear xs := rfl
  rw [shape, Site.append, push]
  rcases Moved.operand rules.stack ops size s log u with ⟨e,h,left,right⟩ | ⟨t,v,h,done,stack,left,right⟩
  · exact .inl ⟨e,h,left,right⟩
  let base := {t with stack := s.stack}
  have supplied : Strings.Supplies d p vm (Moved.empty s) src := by cases src <;> exact given
  obtain ⟨a,bytes⟩ := Option.isSome_iff_exists.mp (Strings.returned producer supplied done stack)
  have empty : d.read base.world u = some [] := rules.constants _ _ _ isBlank _
  change d.read base.world v = some a at bytes
  rw [left,right]
  refine .inr ⟨d,base,h,a,⟨[v],by simp [List.mapM_cons,bytes],rfl⟩,
    ⟨[u,v],by simp [List.mapM_cons,empty,bytes],rfl⟩,?_⟩
  obtain ⟨syntaxOk,w,second,pushOld⟩ :=
    suffix rules (by simpa using valid) found cp (put base v) h
  obtain ⟨z,look,converted⟩ := Text.prepared (s := put base u) rules.strings bytes h
  have pushNew := (Text.push_literal (H := H) found).2.2 vm (put (put base u) z) h
  change d.read base.world w = some b at second
  change d.read base.world z = some a at look
  refine ⟨b,syntaxOk,⟨[u,z],by simp [List.mapM_cons,empty,look],converted⟩,?_⟩
  rw [converted,pushOld,pushNew]
  cases tail <;> exact completed rules.strings (more t done) empty bytes second look (rules.constants _ _ _ found _) h

end Site.Exec.Stack.Trailing
