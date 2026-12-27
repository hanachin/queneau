import IBFWriter

/-! A checked partial isomorphism, with independent reader and writer.
    The validity check is executable on every CLI input. In particular, a
    reader that silently drops a field cannot pass by ignoring the same
    field on both sides of a comparison. -/
namespace IBF

def decode (x : Input) : Except String Raw := do
  let r ← read x
  let y ← emit r
  if y = x then return r else throw "roundtrip"

def encode (r : Raw) : Except String Input := do
  let x ← emit r
  let s ← read x
  if s = r then return x else throw "unrepresentable"

theorem decode_iff {x : Input} {r : Raw} :
    decode x = .ok r ↔ read x = .ok r ∧ emit r = .ok x := by
  cases hr : read x with
  | error => simp [decode, hr, bind, Except.bind]
  | ok a =>
    cases he : emit a with
    | error =>
      simp [decode, hr, he, bind, Except.bind]
      intro eq
      subst r
      simp [he]
    | ok y =>
      by_cases h : y = x
      · subst y
        simp [decode, hr, he, bind, Except.bind, pure, Except.pure]
        rintro rfl
        exact he
      · simp [decode, hr, he, h, bind, Except.bind]
        intro eq
        subst r
        simp [he, h]

theorem encode_iff {r : Raw} {x : Input} :
    encode r = .ok x ↔ emit r = .ok x ∧ read x = .ok r := by
  cases he : emit r with
  | error => simp [encode, he, bind, Except.bind]
  | ok y =>
    cases hr : read y with
    | error =>
      simp [encode, he, hr, bind, Except.bind]
      intro eq
      subst x
      simp [hr]
    | ok a =>
      by_cases h : a = r
      · subst a
        simp [encode, he, hr, bind, Except.bind, pure, Except.pure]
        rintro rfl
        exact hr
      · simp [encode, he, hr, h, bind, Except.bind]
        intro eq
        subst x
        simp [hr, h]

theorem roundtrip {r : Raw} {x : Input} :
    encode r = .ok x ↔ decode x = .ok r := by
  rw [encode_iff, decode_iff, and_comm]

theorem byte_roundtrip {x : Input} {r : Raw} (h : decode x = .ok r) :
    emit r = .ok x ∧ encode r = .ok x :=
  ⟨(decode_iff.mp h).2, roundtrip.mpr h⟩

theorem record_roundtrip {r : Raw} {x : Input} (h : encode r = .ok x) :
    read x = .ok r ∧ decode x = .ok r :=
  ⟨(encode_iff.mp h).2, roundtrip.mp h⟩

def normalize (opts : Options) (r : Raw) : Image :=
  ⟨⟨r.literals, if opts.nodeIds then some r.nodes else none,
                if opts.traceEvents then some r.events else none⟩, r.records⟩

-- The specification is a whitelist of differences. Neither the flags in
-- the call table nor literals, frames, handlers or operands are exceptions.
def Agree (opts : Options) (a b : Raw) : Prop :=
  a.literals = b.literals ∧ a.records = b.records ∧
  (opts.nodeIds = true → a.nodes = b.nodes) ∧
  (opts.traceEvents = true → a.events = b.events)

theorem normalize_iff (opts : Options) (a b : Raw) :
    normalize opts a = normalize opts b ↔ Agree opts a b := by
  cases opts with
  | mk nodes events =>
    cases nodes <;> cases events <;> simp [normalize, Agree] <;> grind

-- Complement of the projection. Permutations and location information
-- are in Layout. IDs and line bits occur on exactly one side of the split.
structure Omitted where
  layout : Layout
  nodes : Option (Array Nodes)
  events : Option LineEvents

def omitted (opts : Options) (r : Raw) : Omitted :=
  ⟨r.layout, if opts.nodeIds then none else some r.nodes,
             if opts.traceEvents then none else some r.events⟩

def restore (kept : Image) (dropped : Omitted) : Raw :=
  ⟨kept.pool.literals, kept.records, dropped.layout,
    kept.pool.nodes.getD (dropped.nodes.getD #[]),
    kept.pool.events.getD (dropped.events.getD #[])⟩

theorem restore_normalize (opts : Options) (r : Raw) :
    restore (normalize opts r) (omitted opts r) = r := by
  cases opts with
  | mk nodes events => cases nodes <;> cases events <;> rfl

theorem restore_bytes (opts : Options) {x : Input} {r : Raw} (h : decode x = .ok r) :
    emit (restore (normalize opts r) (omitted opts r)) = .ok x := by
  rw [restore_normalize]
  exact (byte_roundtrip h).1

theorem no_other_loss {opts : Options} {x y : Input} {a b : Raw}
    (left : decode x = .ok a) (right : decode y = .ok b)
    (kept : normalize opts a = normalize opts b)
    (dropped : omitted opts a = omitted opts b) : x = y := by
  have eq := restore_bytes opts left
  rw [kept, dropped, restore_bytes opts right] at eq
  exact (Except.ok.inj eq).symm

def parse (opts : Options) (input : Input) : Except String Image :=
  (decode input).map (normalize opts)

/-- Link a successful CLI parse to the raw reader, the inverse and the
    two permutations. Applies even when a later graph check is needed. -/
theorem parse_spec {opts : Options} {x : Input} {image : Image}
    (ok : parse opts x = .ok image) :
    ∃ r, read x = .ok r ∧ Orders r ∧ normalize opts r = image ∧
      encode r = .ok x ∧ emit (restore image (omitted opts r)) = .ok x := by
  cases hd : decode x with
  | error => simp [parse, hd, Except.map] at ok
  | ok r =>
    have hr := (decode_iff.mp hd).1
    have eq : normalize opts r = image := by simpa [parse, hd, Except.map] using ok
    subst image
    exact ⟨r, hr, read_orders hr, rfl, roundtrip.mpr hd, restore_bytes opts hd⟩

end IBF
