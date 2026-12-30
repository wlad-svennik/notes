module
public import Std

/-! Fixed-width binary transition rows. The two least significant bits give
direction (right = 1) and write symbol, followed by the next state. -/

@[expose] public section

namespace OpenTuring.Machine.Packed

structure Row where
  next : Nat
  write : Bool
  right : Bool
  deriving DecidableEq, Repr

structure RowFormat where
  targetBits : Nat
  deriving DecidableEq, Repr

/-- A packed transition numeral indexed by the format of its rows. -/
structure Table (format : RowFormat) where
  bits : Nat
  deriving DecidableEq, Repr

namespace RowFormat

/-- The literal replay format has nine state bits and two action bits. -/
abbrev standard : RowFormat := ⟨9⟩
abbrev width (f : RowFormat) := f.targetBits + 2
abbrev capacity (f : RowFormat) := 2 ^ f.targetBits
abbrev radix (f : RowFormat) := 2 ^ f.width

end RowFormat

/-- Read one digit by its linear index in the packed table. -/
def Table.lookup {format : RowFormat} (table : Table format) (index : Nat) : Nat :=
  (table.bits >>> (format.width * index)) % format.radix

namespace RowFormat

def decode (code : Nat) : Row :=
  ⟨code / 4, decide (code / 2 % 2 = 1), decide (code % 2 = 1)⟩

def encode (row : Row) : Nat := 4 * row.next + 2 * row.write.toNat + row.right.toNat

@[simp] theorem decode_encode (r : Row) : decode (encode r) = r := by
  rcases r with ⟨n, w, d⟩
  cases w <;> cases d <;> simp [encode, decode, Nat.mul_comm 4 n] <;> omega

theorem encode_lt (f : RowFormat) (r : Row) (h : r.next < f.capacity) :
    encode r < f.radix := by
  have radix : f.radix = f.capacity * 4 := Nat.pow_add ..
  rcases r with ⟨n,w,d⟩
  cases w <;> cases d <;> simp only [encode, Bool.toNat_false, Bool.toNat_true] <;> simp only at h <;> omega

/-- Pack verified row digits, least significant first. -/
def pack (f : RowFormat) : List (Fin f.radix) → Table f
  | [] => ⟨0⟩
  | d :: ds => ⟨d.val + f.radix * (f.pack ds).bits⟩

theorem lookup_pack (f : RowFormat) (digits : List (Fin f.radix)) (i : Nat)
    (h : i < digits.length) : (f.pack digits).lookup i = (digits[i]).val := by
  induction digits generalizing i with
  | nil => contradiction
  | cons d ds ih =>
    have pos : 0 < f.radix := Nat.pow_pos (by decide)
    cases i with
    | zero => simp [Table.lookup, pack, Nat.mod_eq_of_lt d.isLt]
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [← ih i (by simpa using h)]
      simp only [Table.lookup, pack, Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_succ, Nat.pow_add]
      rw [Nat.mul_comm (2 ^ (f.width * i)) (2 ^ f.width), ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt d.isLt, Nat.zero_add]

/-- The first unrepresentable row, retaining its position and format capacity. -/
structure PackRowsError where
  rowIndex : Nat
  target : Nat
  capacity : Nat
  deriving DecidableEq, Repr

/-- Scan a row suffix, retaining its original starting index in any error. -/
def firstOverflow (capacity : Nat) : List Row → Nat → Option PackRowsError
  | [], _ => none
  | row :: rest, index =>
    if row.next < capacity then firstOverflow capacity rest (index + 1)
    else some ⟨index, row.next, capacity⟩

theorem firstOverflow_eq_none (capacity : Nat) (rows : List Row) (index : Nat) :
    firstOverflow capacity rows index = none ↔ ∀ row ∈ rows, row.next < capacity := by
  induction rows generalizing index with
  | nil => simp [firstOverflow]
  | cons row rest ih =>
    by_cases fits : row.next < capacity <;> simp [firstOverflow, fits, ih]

/-- Pack rows, reporting the first overflow in one indexed validation pass. -/
def packRows (f : RowFormat) (rows : List Row) : Except PackRowsError (Table f) :=
  match h : firstOverflow f.capacity rows 0 with
  | some error => .error error
  | none =>
    have fits : ∀ r ∈ rows, r.next < f.capacity :=
      (firstOverflow_eq_none f.capacity rows 0).mp h
    .ok (f.pack (rows.pmap (fun r hr => ⟨encode r, f.encode_lt r hr⟩) fits))

theorem decode_lookup_packRows (f : RowFormat) (rows : List Row) {table : Table f}
    (ok : f.packRows rows = .ok table) (i : Nat) (hi : i < rows.length) :
    decode (table.lookup i) = rows[i] := by
  unfold packRows at ok
  split at ok
  · contradiction
  · cases ok
    rw [lookup_pack, List.getElem_pmap, decode_encode]
    simpa only [List.length_pmap] using hi

/-- A row count determines the high bits that must be zero. -/
def _root_.OpenTuring.Machine.Packed.Table.Canonical {f : RowFormat} (table : Table f) (rowCount : Nat) : Prop :=
  table.bits < f.radix ^ rowCount

instance {f : RowFormat} (table : Table f) (n : Nat) : Decidable (table.Canonical n) :=
  inferInstanceAs (Decidable (_ < _))

theorem pack_canonical (f : RowFormat) (digits : List (Fin f.radix)) :
    (f.pack digits).Canonical digits.length := by
  induction digits with
  | nil => simp [Table.Canonical, pack]
  | cons d ds ih =>
    change d.val + f.radix * (f.pack ds).bits < f.radix ^ (ds.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm (f.radix ^ ds.length)]
    calc
      _ < f.radix + f.radix * (f.pack ds).bits := Nat.add_lt_add_right d.isLt _
      _ = f.radix * ((f.pack ds).bits + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ih)

theorem packRows_canonical (f : RowFormat) (rows : List Row) {table : Table f}
    (ok : f.packRows rows = .ok table) : table.Canonical rows.length := by
  unfold packRows at ok
  split at ok
  · contradiction
  · rename_i checked
    cases ok
    have fits (r : Row) (hr : r ∈ rows) : r.next < f.capacity := by
      exact (firstOverflow_eq_none f.capacity rows 0).mp checked r hr
    simpa only [List.length_pmap] using
      f.pack_canonical (rows.pmap (fun r hr => ⟨encode r, f.encode_lt r hr⟩) fits)

/-- The imported source supplies an explicit row count and ordered row values. -/
structure _root_.OpenTuring.Machine.Packed.Table.SourceIdentity {f : RowFormat}
    (table : Table f) (rowCount : Nat) (rows : List Row) : Prop where
  canonical : table.Canonical rowCount
  row_count : rows.length = rowCount
  agrees : ∀ (i : Nat) (h : i < rows.length), decode (table.lookup i) = rows[i]

theorem packRows_sourceIdentity (f : RowFormat) (rows : List Row) {table : Table f}
    (ok : f.packRows rows = .ok table) : table.SourceIdentity rows.length rows :=
  ⟨f.packRows_canonical rows ok, rfl, f.decode_lookup_packRows rows ok⟩

end RowFormat

namespace Table
variable {f : RowFormat}

private theorem drop_lookup (t : Table f) (i : Nat) :
    (Table.mk (format := f) (t.bits / f.radix)).lookup i = t.lookup (i+1) := by
  unfold lookup
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_succ, Nat.pow_add,
    Nat.div_div_eq_div_mul, Nat.mul_comm f.radix]

/-- Equal active digits determine the entire numeral once high bits are excluded. -/
theorem Canonical.ext {a b : Table f} {n : Nat} (ha : a.Canonical n) (hb : b.Canonical n)
    (same : ∀ i, i < n → a.lookup i = b.lookup i) : a = b := by
  induction n generalizing a b with
  | zero =>
    cases a; cases b
    simp [Canonical] at ha hb
    simp [ha, hb]
  | succ n ih =>
    have pos : 0 < f.radix := Nat.pow_pos (by decide)
    have drop (t : Table f) (h : t.Canonical (n+1)) :
        (Table.mk (format := f) (t.bits / f.radix)).Canonical n := by
      unfold Canonical at *
      rw [Nat.div_lt_iff_lt_mul pos, ← Nat.pow_succ]
      exact h
    have quot := congrArg Table.bits (ih (drop a ha) (drop b hb) (fun i hi => by
      rw [drop_lookup, drop_lookup]; exact same _ (Nat.succ_lt_succ hi)))
    have lo : a.bits % f.radix = b.bits % f.radix := by
      simpa [lookup] using same 0 (Nat.zero_lt_succ n)
    have bits : a.bits = b.bits := by
      change a.bits / f.radix = b.bits / f.radix at quot
      exact (Nat.mod_add_div a.bits f.radix).symm.trans (by rw [lo, quot, Nat.mod_add_div])
    cases a; cases b; exact congrArg _ bits

theorem SourceIdentity.unique {a b : Table f} {n rows}
    (ha : a.SourceIdentity n rows) (hb : b.SourceIdentity n rows) : a = b := by
  have inverse (x : Nat) : RowFormat.encode (RowFormat.decode x) = x := by
    simp only [RowFormat.encode, RowFormat.decode]
    have bit (q : Nat) : (decide (q % 2 = 1)).toNat = q % 2 := by
      by_cases h : q % 2 = 1
      · simp [h]
      · simp [h]; omega
    rw [bit, bit]; omega
  apply ha.canonical.ext hb.canonical
  intro i hi
  have h : i < rows.length := ha.row_count.symm ▸ hi
  simpa only [inverse] using congrArg RowFormat.encode ((ha.agrees i h).trans (hb.agrees i h).symm)

end Table
end OpenTuring.Machine.Packed
