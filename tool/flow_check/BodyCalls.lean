import BodyImage

/-! Enter a method in the same IBF for an ordinary positional send.
    Dynamic dispatch is external. It returns only an ISeq index, never
    a result, an environment, a return address, or a physical entry PC. -/
namespace Site.Exec.Stack
open Flow Flow.Machine

structure Router (H : Type) where
  selected : Pool → Nat → Label → Bool := fun _ _ _ => false
  lookup : Pool → Nat → Label → Value → H → Option Nat := fun _ _ _ _ _ => none
  -- Allocate an array containing exactly the remaining positional values.
  -- Absence of an allocator is an unsupported call, never an empty array.
  array : List Value → H → Option (Nat × H) := fun _ _ => none

variable {H : Type}

structure Request (H : Type) where
  target : Nat
  ordinal : Nat
  caller : State H
  callee : State H
  event : Mark

def Router.allow (d : Router H) (p : Pool) (i : Nat) (l : Label) := !d.selected p i l

-- MRI 4.1 compile.c stores use_block in bit 12. A yield or
-- block_given? can set it even without an &block parameter. It
-- changes neither the arity nor the layout of positional slots.
-- Keep has_block, keywords, forwarding and all other bits checked.
def positionalFlags (actual expected : Nat) :=
  actual == expected || actual == expected + 4096

-- Required leading arguments followed by optional positional ones.
-- MRI addresses locals from the end of the local table. The defaults
-- live in the instruction stream and are executed from the chosen PC.
def bindPositional (info : Array Nat × Nat) (values : List Value) : Option (Nat × Array Value) := do
  let ⟨fields,slots⟩ := info
  let [1,flags,size,lead,opt,0,_] := fields.toList | none
  guard (positionalFlags flags ((if lead == 0 then 0 else 1) + (if opt == 0 then 0 else 2)))
  guard (lead+opt == size && size ≤ slots && lead ≤ values.length && values.length ≤ size)
  let locals := (values ++ List.replicate (slots-values.length) Value.nil).reverse.toArray
  return (values.length-lead,locals)

-- A named rest parameter after the fixed prefix. The optional
-- initializers still run from the selected entry. Other forms of
-- splat, keywords, posts or argument forwarding remain unsupported.
def bindRest (d : Router H) (info : Array Nat × Nat) (values : List Value) (w : H) :
    Option (Nat × Array Value × H) := do
  let (fields,slots) := info
  let [1,flags,size,lead,opt,0,_] := fields.toList | none
  let fixed := lead + opt
  guard (positionalFlags flags (4 + (if lead == 0 then 0 else 1) + (if opt == 0 then 0 else 2)))
  guard (size == fixed+1 && size ≤ slots && lead ≤ values.length)
  let (id,world) ← d.array (values.drop fixed) w
  let assigned := values.take fixed ++ List.replicate (fixed-values.length) Value.nil
  let locals := (assigned ++ [Value.ref id] ++ List.replicate (slots-size) Value.nil).reverse.toArray
  return (min values.length fixed - lead,locals,world)

def bindMethod (d : Router H) (info : Array Nat × Nat) (values : List Value) (w : H) :
    Option (Nat × Array Value × H) :=
  match bindPositional info values with
  | some (pos,locals) => some (pos,locals,w)
  | none => bindRest d info values w

def prepare (d : Router H) (p : Pool) (info : Nat → Array Nat × Nat)
    (i : Nat) (l : Label) (s : State H) : Option (Request H) := do
  let ⟨"send",_,[.call mid flags argc [],.word 0]⟩ := l | none
  -- ARGS_SIMPLE, with optional FCALL or FCALL|VCALL.
  guard (mid != 0 && (flags == 16 || flags == 20 || (flags == 28 && argc == 0)))
  let receiver :: rest := s.stack.drop argc | none
  let values := (s.stack.take argc).reverse
  let j ← d.lookup p i l receiver s.world
  let (ordinal,locals,world) ← bindMethod d (info j) values s.world
  return ⟨j,ordinal,{s with stack := rest},⟨[],locals,receiver,world⟩,.call i j mid receiver values⟩

def signatures (a : Image) := fun i => signature (atIndex a i)

variable {m : Nat} {args : List String} {a b : Image} {maps : Maps}

theorem prepare_same (h : LinkedImage m args a b maps) (d : Router H) (i : Nat)
    (l : Label) (s : State H) :
    prepare d a.pool (signatures a) i l s = prepare d b.pool (signatures b) i l s := by
  have eq : signatures a = signatures b := funext fun j => (h.bodies j).signature_eq
  rw [eq,h.pool]

-- At the same argument count there are either two related entry PCs or
-- no entry on either side. A missing entry cannot start an execution.
theorem entry_at (h : LinkedImage m args a b maps) (i k : Nat) :
    Option.Rel (fun x y => links (maps i) x y = true)
      (entries (atIndex a i))[k]? (entries (atIndex b i))[k]? := by
  obtain ⟨len,all⟩ := (h.bodies i).optional
  by_cases small : k < (entries (atIndex a i)).length
  · have both : k < ((entries (atIndex a i)).zip (entries (atIndex b i))).length := by
      simp [← len,small]
    have right := len ▸ small
    rw [List.getElem?_eq_getElem small,List.getElem?_eq_getElem right]
    apply Option.Rel.some
    have ok := all _ (List.getElem_mem both)
    simp only [List.getElem_zip] at ok
    exact ok
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt small),
        List.getElem?_eq_none (by omega : (entries (atIndex b i)).length ≤ k)]
    exact .none

end Site.Exec.Stack
