import ReleaseCertificates

/-!
# Total serialized certificate checking

R. Gutin, 14 December 2026.

Certificates are serialized in the prefix format of `Certificate.fields`.
The parser rejects unknown tags, missing fields, incomplete child trees, and
trailing data. Every successful parse accounts for the exact consumed prefix.
-/

namespace ReleaseCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

/-- Depth-fuelled prefix parser. Failed parsing is represented explicitly. -/
def parseFuel : Nat → List Nat → Option (Certificate × List Nat)
| 0, _ => none
| fuel+1, input =>
  match input with
  | 0 :: rest => some (.seed, rest)
  | 1 :: a :: b :: c :: n :: rest => some (.row a b c n, rest)
  | 2 :: a :: b :: rest =>
    match parseFuel fuel rest with
    | some (p, middle) =>
      match parseFuel fuel middle with
      | some (q, tail) => some (.det a b p q, tail)
      | none => none
    | none => none
  | _ => none

theorem Certificate.nodes_le_fields (d : Certificate) :
    d.nodes ≤ d.fields.length := by
  induction d with
  | seed => decide
  | row => exact (by decide : 1 ≤ 5)
  | det a b p q hp hq =>
    simp only [Certificate.nodes, Certificate.fields, List.length_append,
      List.length_cons, List.length_nil]
    omega

/-- A sufficient fuel bound parses the entire certificate and leaves its
arbitrary suffix untouched. -/
theorem parse_fields (d : Certificate) {fuel : Nat}
    (enough : d.nodes ≤ fuel) (tail : List Nat) :
    parseFuel fuel (d.fields ++ tail) = some (d, tail) := by
  induction d generalizing fuel tail with
  | seed =>
    cases fuel with
    | zero => simp [Certificate.nodes] at enough
    | succ fuel => rfl
  | row a b c n =>
    cases fuel with
    | zero => simp [Certificate.nodes] at enough
    | succ fuel => rfl
  | det a b p q hp hq =>
    cases fuel with
    | zero =>
      simp only [Certificate.nodes] at enough
      omega
    | succ fuel =>
      have ep : p.nodes ≤ fuel := by simp only [Certificate.nodes] at enough; omega
      have eq : q.nodes ≤ fuel := by simp only [Certificate.nodes] at enough; omega
      simp only [Certificate.fields, List.append_assoc, List.cons_append,
        List.nil_append, parseFuel, hp ep, hq eq]

/-- The parser's successful result accounts for exactly the consumed prefix. -/
theorem parse_sound (fuel : Nat) {input : List Nat} {d : Certificate}
    {tail : List Nat} (parsed : parseFuel fuel input = some (d, tail)) :
    input = d.fields ++ tail := by
  induction fuel generalizing input d tail with
  | zero => simp [parseFuel] at parsed
  | succ fuel ih =>
    simp only [parseFuel] at parsed
    split at parsed
    · cases parsed
      rfl
    · cases parsed
      rfl
    · rename_i a b rest
      split at parsed
      · rename_i p middle first
        split at parsed
        · rename_i q last second
          cases parsed
          have left := ih first
          have right := ih second
          simp only [Certificate.fields, List.append_assoc, List.cons_append,
            List.nil_append]
          rw [← right, ← left]
        · cases parsed
      · cases parsed
    · cases parsed

/-- Decode exactly one certificate; reject trailing input. -/
def decodeFields (input : List Nat) : Option Certificate :=
  match parseFuel input.length input with
  | some (d, []) => some d
  | _ => none

theorem decode_fields (d : Certificate) : decodeFields d.fields = some d := by
  have h := parse_fields d d.nodes_le_fields []
  simp only [List.append_nil] at h
  simp only [decodeFields, h]

theorem decodeFields_sound {input : List Nat} {d : Certificate}
    (decoded : decodeFields input = some d) : input = d.fields := by
  unfold decodeFields at decoded
  split at decoded
  · rename_i p parsed
    cases decoded
    simpa using parse_sound _ parsed
  · cases decoded

/-- Malformed input is rejected exactly when it is not the serialization of
any certificate tree. This includes every truncated or trailing-data input. -/
theorem decodeFields_none_iff (input : List Nat) :
    decodeFields input = none ↔ ∀ d : Certificate, input ≠ d.fields := by
  constructor
  · intro rejected d same
    rw [same, decode_fields] at rejected
    cases rejected
  · intro malformed
    cases decoded : decodeFields input with
    | none => rfl
    | some d => exact False.elim (malformed d (decodeFields_sound decoded))

def checkFields (input : List Nat) : Option Nat :=
  (decodeFields input).bind Certificate.check

theorem check_fields (d : Certificate) : checkFields d.fields = d.check := by
  simp only [checkFields, decode_fields, Option.bind_some]

theorem checkFields_iff {input : List Nat} {n : Nat} :
    checkFields input = some n ↔
      ∃ d : Certificate, input = d.fields ∧ d.check = some n := by
  constructor
  · intro checked
    unfold checkFields at checked
    cases decoded : decodeFields input with
    | none => simp only [decoded, Option.bind_none] at checked; cases checked
    | some d =>
      simp only [decoded, Option.bind_some] at checked
      exact ⟨d, decodeFields_sound decoded, checked⟩
  · rintro ⟨d, rfl, checked⟩
    exact (check_fields d).trans checked

theorem checkFields_sound {input : List Nat} {n : Nat}
    (checked : checkFields input = some n) : Gate42.Generated n := by
  unfold checkFields at checked
  cases parsed : decodeFields input with
  | none => simp only [parsed, Option.bind_none] at checked; cases checked
  | some d =>
    simp only [parsed, Option.bind_some] at checked
    exact d.check_sound checked

theorem generated_iff_fields (n : Nat) :
    Gate42.Generated n ↔ ∃ input : List Nat, checkFields input = some n := by
  constructor
  · intro generated
    obtain ⟨d, checked⟩ := check_complete generated
    exact ⟨d.fields, by simpa only [check_fields] using checked⟩
  · rintro ⟨input, checked⟩
    exact checkFields_sound checked

example : decodeFields [] = none := rfl
example : decodeFields [3] = none := rfl
example : decodeFields [1, 0, 0] = none := rfl
example : decodeFields [2, 0, 0, 0] = none := rfl
example : decodeFields [0, 0] = none := rfl
example : checkFields [1, 0, 0, 0, 0] = none := rfl
example : checkFields [2, 0, 0, 0, 0] = none := by decide +kernel

#print axioms parse_fields
#print axioms parse_sound
#print axioms decode_fields
#print axioms decodeFields_sound
#print axioms decodeFields_none_iff
#print axioms checkFields_iff
#print axioms checkFields_sound
#print axioms generated_iff_fields

end ReleaseCertificates
