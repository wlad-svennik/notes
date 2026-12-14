import CommandCertificateBounds
import Ready133

/-!
Bounded extraction from the actual reset-and-cursor machine `Port133.walk`.
The protected bottom is excluded from the proof slots by `regs`; every reset
starts a new seed epoch. The exceptional initial payload is discharged one
observed command at a time, without completing an unobserved future epoch.
-/
namespace PortCertificateBounds
open CommandCertificateBounds
open Ranked133
open Port133

def Good (budget : Nat) (s : State) : Prop :=
  ∃ epoch : Nat, ∃ m : M, s.r = regs epoch m ∧ BoundedGood budget m

theorem flag_carry (epoch : Nat) (m : M) (cmd : Cmd) :
    flag (carry epoch m) cmd = flag m cmd := by
  cases cmd <;> rfl

theorem issue_flag (epoch : Nat) (m : M) (cursor : Nat) :
    (advance ⟨regs epoch m, cursor⟩).1 = flag m (fetch cursor).1 := by
  simp only [advance, regs, issue_fetch, flag_carry]

/-- The exact protected-bottom transition preserves the certificate invariant. -/
theorem advance_good {budget : Nat} {s : State} (one : 1 ≤ budget)
    (good : Good budget s) : Good (2*budget+1) (advance s).2 := by
  obtain ⟨epoch, m, eq, gm⟩ := good
  obtain ⟨r, cursor⟩ := s
  simp only at eq
  subst r
  let cmd := (fetch cursor).1
  have transported := Ranked133.transported epoch m cmd
  have gs : BoundedGood (2*budget+1) (step m cmd) := by
    apply (CommandCertificateBounds.good_step one gm cmd).mono
    cases cmd <;> simp only [nextBudget] <;> omega
  by_cases stopped : stop m cmd = true
  · simp only [stopped, ite_true] at transported
    refine ⟨epoch+1, ⟨0, [], 0, (step m cmd).p⟩, ?_, ?_⟩
    · simp only [advance, regs, issue_fetch]
      rw [transported.1, ite_eq_left rfl, transported.2.1, transported.2.2]
      rfl
    · exact (parameter_seed_good _).mono (by omega)
  · have running : stop m cmd = false := Bool.eq_false_iff.mpr stopped
    simp only [running, Bool.false_eq_true, ite_false] at transported
    refine ⟨epoch, step m cmd, ?_, gs⟩
    · simp only [advance, regs, issue_fetch]
      rw [transported]
      have live := Ranked133.live epoch (step m cmd)
      change (pack (carry epoch (step m cmd))).l ≠ 0 at live
      rw [ite_eq_right live]

/-- A true flag reads a genuine bounded proof, never the protected bottom. -/
theorem flag_certificate {budget : Nat} {s : State} (good : Good budget s)
    (hit : (advance s).1 = true) : Small 2 budget := by
  obtain ⟨epoch, m, eq, gm⟩ := good
  obtain ⟨r, cursor⟩ := s
  simp only at eq
  subst r
  rw [issue_flag] at hit
  cases hc : (fetch cursor).1 with
  | man d =>
    simp only [hc, flag, decide_eq_true_eq] at hit
    have safe := gm.2.1
    rw [hit] at safe
    exact safe.even (by decide)
  | mode d => simp [hc, flag] at hit
  | ax d k => simp [hc, flag] at hit

theorem budget_le_bound (budget n : Nat) : budget ≤ bound budget n := by
  have h := bound_mono_right budget (Nat.zero_le n)
  simpa only [bound_zero] using h

/-- A k-command actual Port run has a certificate within an explicit bound. -/
theorem walk_certificate {budget : Nat} {s : State} (one : 1 ≤ budget)
    (good : Good budget s) (k : Nat) (hit : (walk s k).1 = true) :
    Small 2 (bound budget k) := by
  induction k generalizing s budget with
  | zero => cases hit
  | succ k ih =>
    change (advance s).1 || (walk (advance s).2 k).1 = true at hit
    simp only [Bool.or_eq_true] at hit
    rcases hit with first | later
    · exact (flag_certificate good first).mono (budget_le_bound budget (k+1))
    · have result := ih (by omega) (advance_good one good) later
      simpa only [bound_succ] using result

theorem fresh_good : Good 1 Firn133.fresh := by
  exact ⟨2, initial, rfl, initial_good⟩

theorem fresh_certificate (k : Nat) (hit : (walk Firn133.fresh k).1 = true) :
    ∃ d : Derivation 2, d.nodes ≤ 2 ^ (k+1) - 1 := by
  obtain ⟨d, hd⟩ := walk_certificate (by decide) fresh_good k hit
  exact ⟨d, by simpa [bound, Nat.pow_succ, Nat.mul_comm] using hd⟩

theorem frame_certificate (l : List Nat) (h w k : Nat)
    (entry : w = 1 ∨ w = 0 ∧ h ≠ 2) (safe : 2 ∉ l)
    (hit : (walk (Firn133.frame l h w) k).1 = true) :
    ∃ d : Derivation 2, d.nodes ≤ 2 ^ (k+1) - 1 := by
  induction l generalizing h w k with
  | nil =>
    cases k with
    | zero => cases hit
    | succ k =>
      simp only [walk, Firn133.reset h w entry, Bool.false_or] at hit
      obtain ⟨d, hd⟩ := fresh_certificate k hit
      exact ⟨d, Nat.le_trans hd (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) (by omega)) 1)⟩
  | cons a l ih =>
    have ne : a ≠ 2 := by
      intro eq
      exact safe (List.mem_cons.mpr (.inl eq.symm))
    have tail_safe : 2 ∉ l := fun member => safe (List.mem_cons_of_mem _ member)
    cases k with
    | zero => cases hit
    | succ k =>
      simp only [walk, Firn133.step a l h w entry, Bool.false_or] at hit
      obtain ⟨d, hd⟩ := ih a 0 k (.inr ⟨rfl, ne⟩) tail_safe hit
      exact ⟨d, Nat.le_trans hd (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) (by omega)) 1)⟩

/-- Includes the exceptional payload, all resets, and every actual command. -/
theorem first_certificate (k : Nat) (hit : (walk first k).1 = true) :
    ∃ d : Derivation 2, d.nodes ≤ 2 ^ (k+1) - 1 := by
  rw [Firn133.aligned] at hit
  exact frame_certificate _ _ _ k (.inl rfl) Firn133.safe hit

#print axioms advance_good
#print axioms walk_certificate
#print axioms first_certificate
end PortCertificateBounds
