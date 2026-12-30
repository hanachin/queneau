import BodyText

/-! A shared protocol for ordinary, encoding-compatible strings.
    Each law is about one primitive at a time. Argument evaluation and
    the instruction sequence for interpolation are derived separately. -/
namespace Site.Exec.Text
open Flow Flow.Machine

variable {H : Type} {p : Pool} {vm : Runtime H}

def view (s : State H) (vs : List Value) := {s with stack := vs.reverse ++ s.stack}

def response : Allocation H → Except (Result H) (State H)
  | .string v t => .ok (put t v)
  | .raised e t => .error (.raised e t)

def convertTop : Label := ⟨"objtostring",0,[(send "to_s" 0 20).operands.headD (.word 0)]⟩

structure Protocol (d : Strings H) (p : Pool) (vm : Runtime H) : Prop where
  -- A converted object may have a different identity.
  convert : ∀ s v a, d.read s.world v = some a → ∃ w,
    vm.primitive p convertTop (put s v) = .ok (put s w) ∧ d.read s.world w = some a
  select : ∀ s v w b, d.read s.world w = some b →
    vm.primitive p (plain "anytostring") (put (put s v) w) = .ok (put s w)
  plus : ∀ s v w a b, d.read s.world v = some a → d.read s.world w = some b →
    vm.primitive p (send "+" 1) (put (put s v) w) = response (d.allocate (a ++ b) s)
  concat : ∀ s vs bs, vs.mapM (d.read s.world) = some bs →
    vm.primitive p (word "concatstrings" vs.length) (view s vs) = response (d.allocate bs.flatten s)

-- For a second literal the first + allocates a private temporary.
-- This stronger condition explicitly excludes visible effects and
-- failures at that allocation. The two-operand theorem has no such need.
def Temporary (d : Strings H) :=
  ∀ s v w a b, d.read s.world v = some a → d.read s.world w = some b →
    ∃ u, d.allocate (a ++ b) s = .string u s ∧ d.read s.world u = some (a ++ b)

-- Only literals whose original and interpolated load are identical.
-- A template that duplicates a string is a different proof obligation.
abbrev constant := Pieces.frozen

def Frozen (d : Strings H) (p : Pool) :=
  ∀ l v a, constant p l = some (v,a) → ∀ world, d.read world v = some a

variable {d : Strings H} {l : Label} {s : State H} {log : History} {v w : Value} {a b : Bytes}

theorem push_literal (found : constant p l = some (v,a)) :
    literal p l a ∧ literalPart l = l ∧
      ∀ (vm : Runtime H) (s : State H) (log : History),
        scalar p vm l (.live s log) = .live (put s v) log := by
  unfold constant Pieces.frozen at found
  split at found
  · rename_i e i
    simp [Option.bind_eq_some_iff,guard] at found
    obtain ⟨read,lit,mem,_,load,rfl,rfl⟩ := found
    refine ⟨⟨i,lit,read,mem,rfl⟩,rfl,?_⟩
    intro rt t h
    simp [scalar,step,advance,load,record,put]
  · contradiction

theorem converted {z : Value}
    (convert : vm.primitive p convertTop (put (put s v) v) = .ok (put (put s v) z))
    (choose : vm.primitive p (plain "anytostring") (put (put s v) z) = .ok (put s z)) (log : History) :
    asString p vm (.live (put s v) log) = .live (put s z) log := by
  have first : scalar p vm convertTop (.live (put (put s v) v) log) =
      .live (put (put s v) z) log := by
    have h : advance p vm convertTop (put (put s v) v) = (false,applyEffect (.ok (put (put s v) z))) :=
      congrArg (fun r => (false,applyEffect r)) convert
    simp [scalar,step,h,record,applyEffect]
  have last : scalar p vm (plain "anytostring") (.live (put (put s v) z) log) =
      .live (put s z) log := by
    have h : advance p vm (plain "anytostring") (put (put s v) z) = (false,applyEffect (.ok (put s z))) :=
      congrArg (fun r => (false,applyEffect r)) choose
    simp [scalar,step,h,record,applyEffect]
  change scalar p vm (plain "anytostring")
    (scalar p vm convertTop (.live (put (put s v) v) log)) = _
  rw [first,last]

theorem prepared (ops : Protocol d p vm) (ok : d.read s.world v = some a) (log : History) :
    ∃ w, d.read s.world w = some a ∧ asString p vm (.live (put s v) log) =
      .live (put s w) log := by
  obtain ⟨z,convert,read⟩ := ops.convert (put s v) v a ok
  exact ⟨z,read,converted convert (ops.select s v z _ read) log⟩

private theorem allocate {x : State H} {l : Label} {bs : Bytes}
    (primitive : vm.primitive p l x = response (d.allocate bs s))
    (external : advance p vm l x = (false,applyEffect (vm.primitive p l x))) (log : History) :
    scalar p vm l (.live x log) = output d s log bs := by
  cases h : d.allocate bs s <;> simp [scalar,step,external,primitive,h,output,response,applyEffect,record]

theorem addition (ops : Protocol d p vm) (left : d.read s.world v = some a)
    (right : d.read s.world w = some b) (log : History) :
    Final d p vm s log (send "+" 1) (.live (put (put s v) w) log) [a,b] := by
  refine ⟨⟨[v,w],by simp [List.mapM_cons,left,right],rfl⟩,?_⟩
  simpa using allocate (ops.plus s v w a b left right) rfl log

theorem concatenation (ops : Protocol d p vm) {values : List Value} {parts : List Bytes}
    (look : values.mapM (d.read s.world) = some parts) (log : History) :
    Final d p vm s log (word "concatstrings" values.length) (.live (view s values) log) parts :=
  ⟨⟨values,look,rfl⟩,allocate (ops.concat s values parts look) rfl log⟩

-- The copy of the final literal goes straight into the second +.
-- Only its bytes in the current world are required. The prefix copy
-- has a different lifetime: it must survive the dynamic expression.
def SuffixCopy (d : Strings H) (p : Pool) (vm : Runtime H) (l : Label) :=
  l.opcode = "dupstring" → ∀ v a, constant p (literalPart l) = some (v,a) →
    ∀ s, ∃ u, vm.primitive p l s = .ok (put s u) ∧ d.read s.world u = some a

def suffixOK (p : Pool) (l : Label) :=
  ["putobject","dupstring"].contains l.opcode && (constant p (literalPart l)).isSome

def End (p : Pool) : Option Label → Bool
  | none => true
  | some w => suffixOK p w

def Finish (d : Strings H) (p : Pool) (vm : Runtime H) : Option Label → Prop
  | none => True
  | some w => Temporary d ∧ SuffixCopy d p vm w

-- Preserve the previous obligation for a frozen suffix.
theorem frozen_suffix (found : constant p l = some (v,a)) :
    End p (some l) ∧ (Finish d p vm (some l) ↔ Temporary d) := by
  have shape := (push_literal (H := H) found).2.1
  have op : l.opcode = "putobject" := (congrArg Label.opcode shape).symm
  simp [End,suffixOK,op,shape,found,Finish,SuffixCopy]

theorem suffix (rules : Frozen d p)
    (valid : ["putobject","dupstring"].contains l.opcode)
    (found : constant p (literalPart l) = some (v,b)) (cp : SuffixCopy d p vm l)
    (s : State H) (log : History) :
    literal p l b ∧ ∃ w, d.read s.world w = some b ∧
      scalar p vm l (.live s log) = .live (put s w) log := by
  obtain ⟨syntaxOk,_,push⟩ := push_literal (H := H) found
  obtain ⟨op,e,ls⟩ := l
  simp at valid
  rcases valid with rfl | rfl
  · exact ⟨syntaxOk,v,rules _ _ _ found _,push vm s log⟩
  · obtain ⟨u,dup,read⟩ := cp rfl _ _ found s
    refine ⟨syntaxOk,u,read,?_⟩
    have basic : Flow.Machine.advance p vm ⟨"dupstring",e,ls⟩ s =
        (false,applyEffect (vm.primitive p ⟨"dupstring",e,ls⟩ s)) := rfl
    simp only [scalar,step,basic,dup]
    rfl

theorem completed {saved : Value} (ops : Protocol d p vm) (frozen : Frozen d p)
    {tail : Option Label} (valid : End p tail) (finish : Finish d p vm tail)
    (left : d.read s.world v = some a) (copied : d.read s.world saved = some a)
    (right : d.read s.world w = some b) (log : History) :
    let x := Batch.live (put (put s v) w) log
    let endWith := Final d p vm s log
    let asText := asString p vm (.live (put (put s saved) w) log)
    match tail with
    | none => endWith (send "+" 1) x [a,b] ∧ endWith (word "concatstrings" 2) asText [a,b]
    | some q =>
      let temp := scalar p vm (send "+" 1) x
      Holds d s log [a ++ b] temp ∧ Holds d s log [a,b] asText ∧
      ∃ c, literal p q c ∧ endWith (send "+" 1) (scalar p vm q temp) [a ++ b,c] ∧
        endWith (word "concatstrings" 3) (scalar p vm (literalPart q) asText) [a,b,c] := by
  obtain ⟨z,look,converted⟩ := prepared (s := put s saved) ops right log
  change d.read s.world z = some b at look
  have add := addition ops left right log
  have mapped : [saved,z].mapM (d.read s.world) = some [a,b] := by simp [List.mapM_cons,copied,look]
  cases tail with
  | none =>
    dsimp only
    rw [converted]
    exact ⟨add,concatenation ops mapped log⟩
  | some q =>
    obtain ⟨op,lit⟩ := Bool.and_eq_true_iff.mp (show suffixOK p q from valid)
    obtain ⟨⟨last,c⟩,found⟩ := Option.isSome_iff_exists.mp lit
    have tailRead := frozen (literalPart q) last c found s.world
    obtain ⟨tmp,alloc,bytes⟩ := finish.1 s v w a b left right
    obtain ⟨syntaxOk,old,oldRead,oldPush⟩ := suffix frozen op found finish.2 (put s tmp) log
    have newPush := (push_literal found).2.2 vm (put (put s saved) z) log
    change d.read s.world old = some c at oldRead
    have h : scalar p vm (send "+" 1) (.live (put (put s v) w) log) =
        .live (put s tmp) log := by
      rw [add.2]
      simp [output,alloc]
    dsimp only
    rw [h,converted]
    refine ⟨⟨[tmp],by simp [List.mapM_cons,bytes],rfl⟩,⟨[saved,z],mapped,rfl⟩,c,syntaxOk,?_⟩
    rw [oldPush,newPush]
    have all : [saved,z,last].mapM (d.read s.world) = some [a,b,c] := by
      simp [List.mapM_cons,copied,look,tailRead]
    exact ⟨addition ops bytes oldRead log,concatenation ops all log⟩

end Site.Exec.Text
