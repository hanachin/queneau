import Std

/-! MRI's unsigned compact VALUE. The marker byte has as many trailing zero
    bits as there are following bytes. A zero marker carries no high bits.
    No equality test or re-encoding is used in the inverse theorem. -/
namespace IBF.Compact

def width (v : Nat) : Nat :=
  if v < 2^7 then 0 else if v < 2^14 then 1 else
  if v < 2^21 then 2 else if v < 2^28 then 3 else
  if v < 2^35 then 4 else if v < 2^42 then 5 else
  if v < 2^49 then 6 else if v < 2^56 then 7 else 8

def first (n v : Nat) : UInt8 :=
  ((v / 256^n * 2 + 1) * 2^n).toUInt8

def header : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | k+1, v =>
    if v % 2 == 1 then (0, v/2) else
    let (n, high) := header k (v/2)
    (n+1, high)

def tailBytes : Nat → Nat → List UInt8 → List UInt8
  | 0, _, rest => rest
  | n+1, v, rest => tailBytes n (v/256) (v.toUInt8 :: rest)

def collect : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, high, rest => some (high, rest)
  | _+1, _, [] => none
  | n+1, high, x :: xs => collect n (high*256 + x.toNat) xs

def pack (v : Nat) (rest : List UInt8) : List UInt8 :=
  let n := width v
  first n v :: tailBytes n v rest

def unpack : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | x :: xs => let (n, high) := header 8 x.toNat
               collect n high xs

private theorem body_inverse (n v k : Nat) (rest : List UInt8) :
    collect (n+k) (v / 256^n) (tailBytes n v rest) = collect k v rest := by
  induction n generalizing v k rest with
  | zero => simp [tailBytes]
  | succ n ih =>
    rw [show n.succ + k = n + (k+1) by omega, Nat.pow_succ, Nat.mul_comm (256^n), ← Nat.div_div_eq_div_mul, tailBytes, ih]
    rw [collect, Nat.mul_comm, show ∀ x : Nat, x.toUInt8.toNat = x % 256 from fun _ => rfl, Nat.div_add_mod]

private theorem shifted (k n h : Nat) (le : n ≤ k) (fits : k = n → h = 0) :
    header k ((h * 2 + 1) * 2^n) = (n, h) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [header, fits]
  | succ k ih =>
    cases n with
    | zero =>
      rw [header, if_pos (by simp)]
      simp
      omega
    | succ n =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, header, if_neg (by simp), Nat.mul_div_cancel _ (by decide)]
      rw [ih n (by omega) (fun e => fits (by omega))]

private theorem head_inverse (v : Nat) (bound : v < 2^64) :
    header 8 (first (width v) v).toNat = (width v, v / 256^(width v)) := by
  by_cases big : width v = 8
  · rw [big]
    have z : v / 256^8 = 0 := Nat.div_eq_of_lt bound
    simp [first, z]
    decide
  have both : width v < 8 ∧ (v / 256^(width v) * 2 + 1) * 2^(width v) < 256 := by
    generalize hx : width v = n at *
    unfold width at hx
    repeat' split at hx
    all_goals subst n
    all_goals omega
  obtain ⟨le, fits⟩ := both
  unfold first
  rw [show ∀ x : Nat, x.toUInt8.toNat = x % 256 from fun _ => rfl, Nat.mod_eq_of_lt fits]
  exact shifted _ _ _ (by omega) (by omega)

theorem roundtrip (v : Nat) (bound : v < 2^64) (rest : List UInt8) :
    unpack (pack v rest) = some (v, rest) := by
  simp only [pack, unpack, head_inverse v bound]
  exact body_inverse (width v) v 0 rest

end IBF.Compact

/-! Fixed-width words in the header, offset tables and literal payloads
    use the host's little-endian encoding on the supported ABI. -/
namespace IBF.Native

def pack : Nat → Nat → List UInt8 → List UInt8
  | 0, _, rest => rest
  | n+1, v, rest => v.toUInt8 :: pack n (v/256) rest

def unpack : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, rest => some (0, rest)
  | _+1, [] => none
  | n+1, x :: xs => do
    let (high, rest) ← unpack n xs
    return (256 * high + x.toNat, rest)

theorem roundtrip (n v : Nat) (bound : v < 256^n) (rest : List UInt8) :
    unpack n (pack n v rest) = some (v, rest) := by
  induction n generalizing v with
  | zero =>
    have : v = 0 := by simp at bound; omega
    simp [pack, unpack, this]
  | succ n ih =>
    have lt : v/256 < 256^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      rwa [Nat.pow_succ] at bound
    simp [pack, unpack, ih _ lt, Nat.div_add_mod]

end IBF.Native
