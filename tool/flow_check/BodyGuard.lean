import BodyPlan

/-! Embed a checked branching region into the original code. Its graph
    uses a synthetic terminal node. The operational machine never executes
    that node. A taken branch and the ordinary path both reach the real
    instruction following the region, unless an effect stops execution. -/
namespace Site.Exec.Region
open Flow Flow.Machine GuardFlow

variable {H : Type} {p : Pool} {rt : Services H} {b : Body} {g : Graph}

def result (log : History) : Log H → Batch H
  | .limit _ => .stop .invalid log
  | .stuck s => .live s log
  | .stop v => .stop v log
  | .emit e t => result (record log e) t

-- An exhausted trace is never a path through the embedding.
def finished : Log H → Bool
  | .limit _ => false
  | .emit _ t => finished t
  | _ => true

theorem projected (t : Log H) (log : History) : result log (project t) = result log t := by
  induction t generalizing log with
  | emit e t ih =>
    simp only [project,result]
    have save : (match visible e with
      | none => log
      | some v => record log v) = record log e := by
      generalize hv : visible e = v
      cases hp : e.poll <;> simp [visible,hp] at hv <;>
        (repeat' split at hv) <;> subst v <;> simp [record,hp]
    cases he : visible e <;> simp only [he] at save ⊢ <;>
      simp only [result,ih] <;> exact congrArg (fun h => result h t) save
  | _ => rfl

theorem observed (p : Pool) (t : Log H) (log : History) :
    result log (StringConversion.observe p t) = result log t := by
  induction t generalizing log with
  | emit e t ih =>
    simp only [StringConversion.observe,result]
    split
    · rename_i test
      have silent : e.poll = false := by simpa using (Bool.and_eq_true_iff.mp test).1
      simp [record,silent,ih]
    · simp [result,ih]
  | _ => rfl

-- The conversion proof runs the right graph through literal relocation.
-- Here both sides already use the same pool, so require that relocation
-- is the identity at each visited instruction.
def machine (p : Pool) (rt : Services H) (via : Bool) :=
  if via then StringConversion.linked p p rt.vm else step p rt.vm

def links (p : Pool) (via : Bool) (l : Label) :=
  !via || decide (StringConversion.link p p l = some l)

private theorem linked {l : Label} {via : Bool} (ok : links p via l) (rt : Services H) (s : State H) :
    machine p rt via l s = step p rt.vm l s := by
  cases via
  · rfl
  · simp [links] at ok
    simp [machine,StringConversion.linked,ok]

structure Block where
  graph : Graph
  rows : List Handler
  stop : Nat
  count : Nat
  via : Bool

def sentinel : Label := ⟨"adjuststack",0,[.word 0]⟩

def edge (n i : Nat) (op : Op) : Node :=
  ⟨op.label,if op.dest.isSome then [n,i+1] else [i+1]⟩

def outgoing (stop : Nat) (op : Op) : Bool :=
  match op.dest with
  | some dst => stop == dst
  | none => decide (op.label.opcode ≠ "branchif" ∧ op.label.opcode ≠ "branchunless" ∧
      op.label.opcode ≠ "branchnil")

def embeds (p : Pool) (b : Body) (d : Block) : Nat → Nat → Nat → Bool
  | 0,i,pc => i == d.count && pc == d.stop
  | n+1,i,pc =>
    match fetch b pc with
    | none => false
    | some op =>
      decide (d.graph.lookup i = some (edge d.count i op) ∧ active b (nextPC op) = d.rows) &&
        links p d.via op.label && outgoing d.stop op &&
        embeds p b d n (i+1) (nextPC op)

def ok (p : Pool) (b : Body) (d : Block) (pc : Nat) :=
  decide (0 < d.count ∧ d.graph.lookup d.count = some ⟨sentinel,[]⟩) &&
    embeds p b d d.count 0 pc

def trace (p : Pool) (rt : Services H) (d : Block) (i n : Nat) (s : State H) :=
  Flow.run d.graph (machine p rt d.via) n (some i) s

private theorem boundary {d : Block}
    (last : d.graph.lookup d.count = some ⟨sentinel,[]⟩) (p : Pool) (rt : Services H)
    (s : State H) (m : Nat) (log : History) :
    finished (trace p rt d d.count (m+2) s) ∧
      result log (trace p rt d d.count (m+2) s) = .live s log := by
  have id : links p d.via sentinel := by cases d.via <;> rfl
  simp only [trace,Flow.run,last,linked id]
  cases s; simp [step,advance,sentinel,Flow.run,finished,result,record]

def permitted (allow : Label → Bool) (g : Graph) := g.all fun row => allow row.2.label

variable {allow : Label → Bool}

private theorem follow {d : Block} {i pc n : Nat}
    (last : d.graph.lookup d.count = some ⟨sentinel,[]⟩)
    (valid : embeds p b d n i pc) (ok : permitted allow d.graph) (rt : Services H)
    (m : Nat) (s : State H) (log : History) :
    let t := trace p rt d i (n+m+2) s
    finished t ∧ ∃ k, (0 < n → 0 < k) ∧
      Path p rt b allow k ⟨.pc pc s,log⟩ (resume d.rows d.stop (result log t)) := by
  induction n generalizing i pc s log with
  | zero =>
    simp [embeds] at valid
    obtain ⟨rfl,rfl⟩ := valid
    obtain ⟨fin,out⟩ := boundary last p rt s m log
    simp only [Nat.zero_add,fin,out]
    exact ⟨trivial,0,by simp,.nil⟩
  | succ n ih =>
    simp only [embeds] at valid
    split at valid
    · contradiction
    rename_i op found
    simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨node,rows⟩,rel⟩,dest⟩,tail⟩ := valid
    have allowed : allow op.label := by
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp node
      exact List.all_eq_true.mp ok (i,edge d.count i op) (by rw [eq]; simp)
    have time : n+1+m+2 = n+m+2+1 := by omega
    have same : (edge d.count i op).label = op.label := rfl
    simp only [trace]
    rw [time,Flow.run,node]
    simp only [same,linked rel]
    cases he : step p rt.vm op.label s with
    | mk event move =>
      have ticked : tick p rt b ⟨.pc pc s,log⟩ = action b op (record log event) move := by
        simp only [tick,found,he]
      simp only [finished,result]
      cases move with
      | stop v =>
        refine ⟨rfl,1,by simp,.cons found allowed ?_⟩
        rw [ticked,action,rows]
        exact .nil
      | take k t =>
        have choices := successor (show (step p rt.vm op.label s).2 = .take k t from congrArg Prod.snd he)
        by_cases taken : k = 0 ∧ op.dest.isSome
        · obtain ⟨rfl,has⟩ := taken
          obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp has
          simp [outgoing,hz] at dest
          obtain ⟨fin,out⟩ := boundary last p rt t (n+m) (record log event)
          simp only [edge,hz,Option.isSome_some,if_true,List.getElem?_cons_zero]
          refine ⟨fin,1,by simp,.cons found allowed ?_⟩
          rw [ticked,action,hz]
          unfold trace at out
          rw [out,dest]
          exact .nil
        have pass : (edge d.count i op).edges[k]? = some (i+1) ∧
            (if k == 0 then op.dest.getD (nextPC op) else nextPC op) = nextPC op := by
          cases hd : op.dest with
          | none =>
            simp [outgoing,hd] at dest
            rcases choices with z | ⟨_,test⟩
            · simp [edge,hd,z]
            · simp [dest.1,dest.2.1,dest.2.2] at test
          | some j =>
            simp [hd] at taken
            have one := (choices.resolve_left taken).1
            simp [edge,hd,one]
        simp only [pass.1]
        obtain ⟨fin,u,_,eq⟩ := ih tail t (record log event)
        refine ⟨fin,u+1,by simp,.cons found allowed ?_⟩
        rw [ticked,action,pass.2]
        exact eq

def block (b : Body) (g : Graph) (endPC : Nat) (via : Bool) : Block :=
  ⟨g,active b endPC,endPC,g.length-1,via⟩

def requires (p : Pool) (vm : Runtime H) (g : Graph) (s : State H) :
    Option Contracts.Need → Prop
  | some c => Facts.Allocations p vm ∧ Contracts.Requires p g c vm s
  | none => ∃ exact, StringConversion.Identity p vm exact

def pre (args : List String) (p : Pool) (vm : Runtime H) (g h : Graph) (s : State H) : Prop :=
  match Guard.proveGraphs args p g h with
  | none => False
  | some q => requires p vm g s q.need

def check (args : List String) (p : Pool) (a b : Body) (r : Links)
    (kind : Nat) (g h : Graph) (i j u v : Nat) : Bool :=
  match Guard.proveGraphs args p g h with
  | none => false
  | some q =>
    kind == q.kind && r u v && ok p a (block a g u false) i &&
      ok p b (block b h v q.need.isNone) j

private theorem transfer {d : Block} {i : Nat} (checked : ok p b d i)
    (pass : permitted allow d.graph) (rt : Services H) (s : State H) (log : History) {n : Nat} (enough : d.count ≤ n) :
    ∃ k, 0 < k ∧ Path p rt b allow k ⟨.pc i s,log⟩
      (resume d.rows d.stop (result log (trace p rt d 0 (n+2) s))) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨_,k,pos,eq⟩ := follow checked.1.2 checked.2 pass rt (n-d.count) s log
  rw [Nat.add_sub_of_le enough] at eq
  exact ⟨k,pos checked.1.1,eq⟩

private theorem same {args : List String} {h : Graph} {kind : Nat} {c : Option Contracts.Need}
    {a : Body} {u v : Nat} {s : State H}
    (cert : Guard.Agreement args p g h kind c) (needed : requires p rt.vm g s c)
    (log : History) (n : Nat) (large : 2*GuardIBF.depth + Contracts.limit < n)
    (more : 3*StringConversion.depth < n) :
    result log (trace p rt (block a g u false) 0 n s) =
      result log (trace p rt (block b h v c.isNone) 0 n s) := by
  cases c with
  | some c =>
    obtain ⟨_,_,_,proof⟩ := cert
    obtain ⟨alloc,law⟩ := needed
    have eq := congrArg (result log) (proof rt.vm alloc s law s .entry n large)
    rw [projected,projected] at eq
    exact eq
  | none =>
    obtain ⟨_,_,proof⟩ := cert
    obtain ⟨exact,laws⟩ := needed
    have eq := congrArg (result log) (proof rt.vm exact laws s (by simp) n n more more)
    rw [observed,observed] at eq
    exact eq

theorem sound {args : List String} {h : Graph} {kind : Nat}
    {a : Body} {r : Links} {i j u v : Nat} {s : State H} (closed : Closed r a b)
    (valid : check args p a b r kind g h i j u v)
    (perms : permitted allow g ∧ permitted allow h)
    (needed : pre args p rt.vm g h s) (log : History) :
    Hop p rt a b r allow i j s log := by
  unfold pre at needed
  unfold check at valid
  cases eq : Guard.proveGraphs args p g h <;> rw [eq] at valid needed
  · contradiction
  rename_i q
  simp only [Bool.and_eq_true] at valid
  obtain ⟨⟨⟨_,uv⟩,left⟩,right⟩ := valid
  let d := block a g u false
  let e := block b h v q.need.isNone
  let n := d.count + e.count + 2*GuardIBF.depth + Contracts.limit + 3*StringConversion.depth
  obtain ⟨k,hk,l⟩ := transfer left perms.1 rt s log (n := n) (by change d.count ≤ n; unfold n; omega)
  obtain ⟨m,hm,w⟩ := transfer right perms.2 rt s log (n := n) (by change e.count ≤ n; unfold n; omega)
  refine ⟨k,m,_,_,hk,hm,l,w,?_⟩
  rw [same q.proof needed log (n+2) (by unfold n; omega) (by unfold n; omega)]
  cases result log (trace p rt (block b h v q.need.isNone) 0 (n+2) s) with
  | live => exact .pc uv
  | stop => exact .finish (closed _ _ uv) _ _

end Site.Exec.Region
