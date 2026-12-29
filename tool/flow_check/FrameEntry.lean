import FrameComposition

/-! Entry-level audit for a mixed proof. It is not part of admission.
    Reuse the stack analyses only after relating the two machines.
    Restrict routing to calls, read the lexical parent at each step,
    and decline this extra report if allocation has its own two edges.
    The underlying mixed theorem remains valid for either edge. -/
namespace Site.Exec.Frames.Mixed
open Flow Flow.Machine Stack

variable {a b : Image} {H : Type} {u : Engine H} {i x : Nat} {op : Op}

def plainImage (a : Image) : Bool :=
  a.bodies.toList.all fun body => body.code.toList.all (·.label.opcode != "opt_new")

def stackHost (u : Engine H) : Host H :=
  {u.host with
    vm := fun j => reading (u.parent j) (u.host.vm j)
    router := {u.host.router with
      selected := fun p j l => GuardFlow.hasCall l && u.host.router.selected p j l}}

theorem allow (u : Engine H) (p : Pool) (i : Nat) (l : Label) :
    (stackHost u).router.allow p i l =
      (!GuardFlow.hasCall l || u.host.router.allow p i l) := by
  simp [stackHost,Router.allow]

private theorem alloc (ok : plainImage a) (found : fetch (atIndex a i) x = some op) :
    (op.label.opcode == "opt_new") = false := by
  have h := Array.mem_of_find?_eq_some found
  unfold atIndex at h
  cases read : a.bodies[i]? with
  | none => simp [read,missing] at h
  | some f =>
    simp only [read,Option.getD_some] at h
    exact beq_eq_false_iff_ne.mpr (bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp ok f
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? read))) op (Array.mem_toList_iff.mpr h)))

theorem advance_eq (ok : plainImage a) (u : Engine H) (p : Run H) :
    (Frames.advance a u p).1 = Stack.advance a (stackHost u) p.1 := by
  obtain ⟨⟨i,rest,place,log⟩,vs⟩ := p
  cases place with
  | trap =>
    simp only [Frames.advance,Stack.advance,enter,handle,service,stackHost]
  | done => cases rest <;> rfl
  | pc x s =>
    simp only [Frames.advance,Stack.advance]
    cases found : fetch (atIndex a i) x with
    | none => rfl
    | some op =>
      simp only [execute,alloc ok found,if_neg Bool.false_ne_true,allow]
      split <;> rfl

theorem process (ok : plainImage a) (u : Engine H) (p : Run H) (n : Nat) :
    (walk (Frames.advance a u) n p).1 = Stack.run a (stackHost u) n p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold Stack.run
    rw [walk,walk,ih,advance_eq ok]
    rfl

-- On the images supported by both machines, a mixed proof asks for
-- precisely the ordinary stack conditions on the filtered plan. It
-- cannot impose any extra premise on a move, a leave or a shared op.
theorem conditions_iff (simple : plainImage a) {args : List String} {f : Maps} {p : Run H} :
    Inputs args a f u p ↔ Stack.Conditions args a (obligations f) (stackHost u) p.1 := by
  have route (j : Nat) : (stackHost u).router.allow a.pool j = Trace.inlineAt u a.pool j :=
    funext (allow u _ _)
  simp only [Inputs,Stack.Conditions,process simple,route]
  rfl

-- The earlier composition theorem takes NumberAdmission.Inputs. Its
-- ordinary contracts already suffice for every visit on this plan.
-- Neither a new declaration nor an assumption about intermediate
-- images is needed to apply the mixed execution theorem.
theorem of_existing {args : List String} {p : Run H} (ev : Checked args a b)
    (simple : plainImage a)
    (facts : NumberAdmission.Inputs args a b (obligations (maps args a b)) (stackHost u) p.1) :
    Inputs args a (maps args a b) u p := by
  apply (conditions_iff simple).mpr
  intro n j rest pc s log seen t mem eq
  subst pc
  have member := (List.mem_filter.mp mem).1
  have prev := facts j t mem
  rw [if_pos (authorized_site ev member)] at prev
  have h := prev s ⟨n,rest,log,seen⟩ log
  have required := (List.mem_filter.mp mem).2
  have eligibleSite {w xs} (row : Witness args a b j w xs) (m : t ∈ w) : eligible w t := by
    cases row with
    | regular _ _ ok => exact List.all_eq_true.mp ok t m
    | moving =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      rfl
  have here := eligibleSite (ev.rows j) member
  cases kind : t.part <;> simp [kind,eligible,needsContract] at required here
  rw [kind] at h
  exact h

variable {args : List String} {α : Type} {y n : Nat} {s : State H}
  {cs : List (Context.Claim α)} {left right : IBF.Input}

theorem entry (f : Context.Scheme α) (ev : Checked args a b) (simple : plainImage a)
    (row : f.gather args a (maps args a b) i = some cs)
    (first : (x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i)))
    (calls : Scope.Opaque a u.host) (given : f.Holds args a (stackHost u) s x cs) :
    Trace.Agreement a b u (maps args a b) (Frames.entry i x s) (Frames.entry i y s) := by
  have external : Scope.Opaque a (stackHost u) := by
    intro j
    funext l
    simp [allow,calls j]
  have init : Origin.Started a (start i x s) := by
    refine ⟨i,x,s,rfl,?_⟩
    rcases first with ⟨rfl,rfl⟩ | mem
    · simp [Origin.entry]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (List.of_mem_zip mem).1))
  refine agreement ev ⟨⟨.nil,.pc ?_⟩,rfl⟩ ?_
  · rcases first with ⟨rfl,rfl⟩ | opt
    · exact (ev.linked.bodies i).entry
    · exact (ev.linked.bodies i).optional.2 _ opt
  · exact (conditions_iff simple).mpr (f.conditions row init external given).restrict

def Inventory (f : Context.Scheme α) (args : List String) (a b : Image) : Prop :=
    ∀ rows, f.inventory args a (maps args a b) = some rows →
        rows.length = a.bodies.size ∧ rows.length = b.bodies.size ∧
        ∀ i, i < a.bodies.size → ∃ cs, rows[i]? = some cs ∧
          ∀ {H : Type} (u : Engine H) (x y : Nat) (s : State H),
            ((x = 0 ∧ y = 0) ∨ (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
            Scope.Opaque a u.host → f.Holds args a (stackHost u) s x cs →
            Trace.Agreement a b u (maps args a b) (Frames.entry i x s) (Frames.entry i y s)

theorem inventory (f : Context.Scheme α) (ev : Checked args a b) (simple : plainImage a) :
    Inventory f args a b := by
  intro rows inventory
  obtain ⟨size,gather⟩ := f.indexed inventory
  refine ⟨size,size.trans ev.linked.size,?_⟩
  intro i bound
  have row := List.getElem?_eq_getElem (l := rows) (i := i) (by omega)
  refine ⟨_,row,?_⟩
  intro H u x y s first calls given
  exact entry f ev simple ((gather i bound).trans row) first calls given

theorem file (f : Context.Scheme α) (ok : verify args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ Checked args a b ∧
      (plainImage a → Inventory f args a b) := by
  obtain ⟨a,b,h,pass,_⟩ := decoded ok
  exact ⟨a,b,h,checked pass,inventory f (checked pass)⟩

end Site.Exec.Frames.Mixed
