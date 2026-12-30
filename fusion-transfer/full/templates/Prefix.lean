import Clock

namespace Micro
open Port133 (State walk advance arrives)
open Wall (program)
open CountUp (unpair)

-- Each missed command contributes at least one graph transition, and the
-- entire concatenation has no earlier visit to the halt label.
theorem prefix_live (s : State) (k : Nat) (h : (walk s k).1 = false) :
    ∃ n, k ≤ n ∧ Wall.walk program n (proj s) = proj (walk s k).2 ∧
      ∀ j, j < n → (Wall.walk program j (proj s)).1 ≠ program.halt := by
  induction k generalizing s with
  | zero => exact ⟨0,Nat.le_refl _,rfl,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have d := dispatch s
    simp only [walk, Bool.or_eq_false_iff] at h
    rw [ite_eq_right (by simp [h.1])] at d
    obtain ⟨n,hn,en,ln⟩ := d.count
    obtain ⟨m,hm,em,lm⟩ := ih (advance s).2 h.2
    refine ⟨n+m,by omega,?_,?_⟩
    · unfold proj
      rw [walk_add,en]
      exact em
    · intro j hj
      by_cases hjn : j < n
      · exact ln j hjn
      · unfold proj
        rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hjn),walk_add,en]
        exact lm (j-n) (by omega)

-- An arbitrary graph hit witness bounds the number of packed commands
-- needed for a witness. This bound concerns the dense graph clock.
theorem reflect_bound (s : State) (n : Nat)
    (e : (Wall.walk program n (proj s)).1 = program.halt) :
    ∃ k, k ≤ n ∧ (walk s k).1 = true := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases f : (advance s).1 = true
    · have pos : 0 < n := by
        cases n with
        | zero => exact ((show (6 : Nat) ≠ @@PC0@@ by decide) e).elim
        | succ n => exact Nat.succ_pos _
      exact ⟨1,pos,by simp only [walk,f,Bool.true_or]⟩
    · have d := dispatch s
      rw [ite_eq_right f] at d
      obtain ⟨k,hk,ev,early⟩ := d.count
      have le : k ≤ n := Nat.le_of_not_lt fun a => early n a e
      unfold proj at e
      rw [← Nat.add_sub_of_le le,walk_add,ev] at e
      obtain ⟨j,hj,q⟩ := ih (n-k) (by omega) (advance s).2 e
      exact ⟨j+1,by omega,by simp only [walk,q,Bool.or_true]⟩

theorem infinite_iff (s : State) :
    (∀ n, (Wall.walk program n (proj s)).1 ≠ program.halt) ↔
      ∀ k, (walk s k).1 = false := by
  simpa only [Wall.Hit, arrives, not_exists, Bool.not_eq_true] using not_congr (agrees s)

def triggered (s : State) : Prop :=
  (unpair s.w).1 = 0 ∧ s.r.h = 2

theorem literal_flag (s : State) : (advance s).1 = true ↔ triggered s := by
  unfold advance Port133.issue triggered
  cases e : unpair s.w with
  | mk a b =>
    match a with
    | 0 => simp
    | 1 => simp
    | _+2 => simp

theorem first_trigger (s : State) :
    arrives s ↔ ∃ k, (walk s k).1 = false ∧ triggered (walk s k).2 := by
  constructor
  · rintro ⟨n,hn⟩
    induction n generalizing s with
    | zero => contradiction
    | succ n ih =>
      cases e : (advance s).1 with
      | true => exact ⟨0,rfl,(literal_flag s).mp e⟩
      | false =>
        simp only [walk,e,Bool.false_or] at hn
        obtain ⟨k,hk,q⟩ := ih _ hn
        exact ⟨k+1,by simp only [walk,e,Bool.false_or,hk],q⟩
  · rintro ⟨k,hprev,q⟩
    clear hprev
    refine ⟨k+1,?_⟩
    induction k generalizing s with
    | zero =>
      have e := (literal_flag s).mpr q
      simp only [walk,e,Bool.true_or]
    | succ k ih =>
      have e := ih (advance s).2 q
      rw [walk]
      simp only [e,Bool.or_true]

#print axioms prefix_live
#print axioms reflect_bound
#print axioms infinite_iff
#print axioms first_trigger
end Micro
