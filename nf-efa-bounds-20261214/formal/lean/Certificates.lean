import Recoding

/-!
# Executable finite certificates for the pure NF recoding

Certificates contain numerical fields and explicit finite trees. `check`
returns a conclusion only after checking every guard and inference. Its
soundness and completeness are proved below. The executable recodings
preserve successful verification and the number of proof nodes.
-/
namespace NF130Transfer
open CountUp (I E)
open Gate42 (recode recode_pos)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- False selects the source calculus; true the archived NF130 calculus. -/
def rows (new : Bool) (a b c : Nat) : List Nat :=
  if new then Gate42.kept a b c else Old.kept a b c

inductive Certificate where
  | zero
  | row (a b c conclusion : Nat)
  | det (antecedent consequent : Nat) (implication premise : Certificate)
  deriving Repr, BEq, DecidableEq

namespace Certificate

def nodes : Certificate → Nat
  | .zero => 1
  | .row _ _ _ _ => 1
  | .det _ _ p q => 1 + p.nodes + q.nodes

/-- Total executable checker, with no proof oracle. -/
def check (new : Bool) : Certificate → Option Nat
  | .zero => some 0
  | .row a b c n =>
    if 0 < c ∧ n ∈ rows new a b c then some n else none
  | .det u v p q =>
    if check new p = some (E u v) ∧ check new q = some u then some v else none

/-- Uniform checker soundness for any interpretation of the rules. -/
theorem check_sound (new) (P : Nat → Prop)
    (hz : P 0)
    (hr : ∀ a b c n, 0 < c → n ∈ rows new a b c → P n)
    (hd : ∀ u v, P (E u v) → P u → P v)
    (d : Certificate) {n} (h : d.check new = some n) : P n := by
  induction d generalizing n with
  | zero =>
    simp only [check, Option.some.injEq] at h
    subst n
    exact hz
  | row a b c z =>
    simp only [check] at h
    split at h
    · rename_i hg
      have e : z = n := Option.some.inj h
      subst n
      exact hr a b c z hg.1 hg.2
    · cases h
  | det u v p q ihp ihq =>
    simp only [check] at h
    split at h
    · rename_i hg
      have e : v = n := Option.some.inj h
      subst n
      exact hd u v (ihp hg.1) (ihq hg.2)
    · cases h

theorem old_sound {d n} (h : check false d = some n) : Old.Generated n :=
  check_sound false Old.Generated Old.Generated.zero
    (fun a b c n hp hq => Old.Generated.row a b c n hp hq)
    (fun _ _ hp hq => Old.Generated.det hp hq) d h

theorem new_sound {d n} (h : check true d = some n) : Gate42.Generated n :=
  check_sound true Gate42.Generated Gate42.Generated.zero
    (fun a b c n hp hq => Gate42.Generated.row a b c n hp hq)
    (fun _ _ hp hq => Gate42.Generated.det hp hq) d h

theorem old_complete {n} (h : Old.Generated n) :
    ∃ d, check false d = some n := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | row a b c n hp hq =>
    exact ⟨.row a b c n, by simp [check, rows, hp, hq]⟩
  | @det u v _ _ hi ha =>
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := ha
    exact ⟨.det u v p q, by simp only [check, hp, hq, and_self, ↓reduceIte]⟩

theorem new_complete {n} (h : Gate42.Generated n) :
    ∃ d, check true d = some n := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | row a b c n hp hq =>
    exact ⟨.row a b c n, by simp [check, rows, hp, hq]⟩
  | @det u v _ _ hi ha =>
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := ha
    exact ⟨.det u v p q, by simp only [check, hp, hq, and_self, ↓reduceIte]⟩

/-- Back=false is old-to-new; back=true is new-to-old. -/
def translate (back : Bool) : Certificate → Certificate
  | .zero => .zero
  | .row a b c n => .row (recode back a) (recode back b)
      (recode back c) (formula back n)
  | .det u v p q => .det (formula back u) (formula back v)
      (translate back p) (translate back q)

theorem translate_nodes (back d) : (translate back d).nodes = d.nodes := by
  induction d with
  | zero => rfl
  | row => rfl
  | det u v p q ihp ihq => simp only [translate, nodes, ihp, ihq]

theorem translated_rows (back a b c) (hp : 0 < c) :
    (rows back a b c).map (formula back) =
      rows (!back) (recode back a) (recode back b) (recode back c) := by
  cases back with
  | false => exact forward_kept a b c hp
  | true => exact backward_kept a b c hp

/-- Successful validation is preserved by the executable translator. -/
theorem translate_checked (back d) {n} (h : check back d = some n) :
    check (!back) (translate back d) = some (formula back n) := by
  induction d generalizing n with
  | zero =>
    simp only [check, Option.some.injEq] at h
    subst n
    simp only [translate, check, formula_zero]
  | row a b c z =>
    simp only [check] at h
    split at h
    · rename_i hg
      have e : z = n := Option.some.inj h
      subst n
      have hp := recode_pos back c hg.1
      have hq : formula back z ∈
          rows (!back) (recode back a) (recode back b) (recode back c) := by
        rw [← translated_rows back a b c hg.1]
        exact List.mem_map_of_mem hg.2
      simp only [translate, check, hp, hq, and_self, ↓reduceIte]
    · cases h
  | det u v p q ihp ihq =>
    simp only [check] at h
    split at h
    · rename_i hg
      have e : v = n := Option.some.inj h
      subst n
      have hp := ihp hg.1
      have hq := ihq hg.2
      rw [formula_E] at hp
      simp only [translate, check, hp, hq, and_self, ↓reduceIte]
    · cases h

theorem translated_target (back d) (h : check back d = some 2) :
    check (!back) (translate back d) = some 2 := by
  simpa only [formula_two] using translate_checked back d h

theorem target_certificate_iff :
    (∃ d, check false d = some 2) ↔ (∃ d, check true d = some 2) := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨translate false d, translated_target false d h⟩
  · rintro ⟨d, h⟩
    exact ⟨translate true d, translated_target true d h⟩

#print axioms old_sound
#print axioms new_sound
#print axioms old_complete
#print axioms new_complete
#print axioms translate_checked
#print axioms translate_nodes
#print axioms target_certificate_iff
end Certificate
end NF130Transfer
