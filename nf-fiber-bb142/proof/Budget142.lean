import March133
namespace Ranked133
open CountUp (pair unpair pair_unpair unpair_pair I E)
open FixedFields (tail half highest lower)
set_option maxHeartbeats 2000000

def tag : Cmd → Nat
  | .man _ => 0
  | .mode _ => 1
  | .ax _ k => k+2

def arg : Cmd → Nat
  | .man d | .mode d | .ax d _ => d

theorem encoding (c : Cmd) (x : Nat) : put c x = pair (tag c) (pair (arg c) x) := by
  cases c <;> rfl

def budget (x : Nat) := (unpair (tail x)).1 + tail (tail x)

theorem budget_put (c : Cmd) (x : Nat) : budget (put c x) = arg c + x := by
  simp only [encoding,budget,tail,unpair_pair]

theorem budget_le (x : Nat) : budget x ≤ tail x := by
  have e := pair_unpair (tail x)
  have h := FixedFields.tri ((unpair (tail x)).1+(unpair (tail x)).2)
  unfold pair at e
  change (unpair (tail x)).1+(unpair (tail x)).2 ≤ tail x
  omega

theorem budget_fetch (x : Nat) : budget x = arg (fetch x).1 + (fetch x).2 := by
  simpa only [put_fetch] using budget_put (fetch x).1 (fetch x).2

theorem step_cost (m : M) (c : Cmd) :
    (step m c).t + (step m c).p ≤ m.t + m.p + arg c := by
  cases c <;> simp only [step,feed,arg]
  all_goals try split
  all_goals omega

theorem Ends.cost {m : M} {x w r} (p : Ends m x w r) :
    (run m w).t ≤ m.t + m.p + budget x := by
  induction p with
  | @last m x h =>
    have := step_cost m (fetch x).1
    rw [run,run,budget_fetch]
    omega
  | @more m x w r h p ih =>
    have := step_cost m (fetch x).1
    have := budget_le (fetch x).2
    have := half (fetch x).2
    rw [run,budget_fetch]
    omega

theorem first_bound {u x w r} (p : Ends ⟨0,[],0,u⟩ x w r) :
    (run ⟨0,[],0,u⟩ w).t ≤ tail (tail x) := by
  rw [show tail (tail x) = (fetch x).2 from (fetch_rest _).symm]
  cases p with
  | last h =>
    rw [run,run]
    cases e : (fetch x).1 <;> simp [step,feed,E]
  | @more _ x w r h p =>
    let m : M := ⟨0,[],0,u⟩
    have e : (step m (fetch x).1).t = 0 ∧ (step m (fetch x).1).p = 0 := by
      cases a : (fetch x).1 <;> simp [a,stop] at h <;> exact ⟨rfl,rfl⟩
    dsimp only [m] at e
    obtain ⟨et,ep⟩ := e
    have := p.cost
    have := budget_le (fetch x).2
    have := half (fetch x).2
    rw [run]
    omega

theorem tail_cap {x a : Nat} (h : x < pair 0 a) : tail x < a := by
  apply Nat.lt_of_not_ge
  intro q
  have g : a ≤ (unpair x).2 := q
  have := lower 0 a (unpair x).1 (unpair x).2 (by omega) g
  rw [pair_unpair] at this
  omega

theorem budget_bound {x a : Nat} (h : tail x < pair a 0) : budget x < a := by
  apply Nat.lt_of_not_ge
  intro bad
  have := lower a 0 (unpair (tail x)).1 (unpair (tail x)).2
    (by rw [Nat.add_zero]; exact bad) (Nat.zero_le _)
  rw [pair_unpair] at this
  omega

theorem budget_square (x : Nat) : budget x * budget x ≤ 2*tail x + 1 := by
  have e := pair_unpair (tail x)
  change budget x * (budget x + 1) / 2 + tail (tail x) = tail x at e
  rw [Nat.mul_add,Nat.mul_one] at e
  omega
end Ranked133
