import Budget142
namespace Ranked133
open CountUp (pair unpair E I)
open FixedFields (tail half lower)
set_option maxHeartbeats 2000000

theorem zero_cursor {m : M} {x w r} (p : Ends m x w r) (h : x=0) :
    (run m w).t = m.t := by
  induction p with
  | last => subst_vars; rfl
  | more _ _ ih =>
    subst_vars
    rw [run,ih rfl]
    rfl

theorem gen_front (h u k : Nat) : ∃ l,
    gen h u k = Gate42.rF 0 u (h+k+1) :: Gate42.rD 0 u (h+k+1) :: l := by
  induction k generalizing h with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨t,e⟩ := ih (h+1)
    rw [gen,e,show h+(k+1)+1=h+1+k+1 by omega]
    exact ⟨_,rfl⟩

theorem fresh_cache (m : M) (a k : Nat) (h : 32 ≤ m.h+k+1) :
    32 ≤ (step m (.ax a k)).h ∧ 32 ≤ (step m (.ax a k)).s.headD 0 := by
  obtain ⟨t,e⟩ := gen_front m.h (m.p+a) k
  rw [step,e]
  change 32 ≤ Gate42.rF _ _ _ ∧ 32 ≤ Gate42.rD _ _ _
  constructor
  · unfold Gate42.rF E
    exact Nat.le_trans (Loose.bigr _ _ _ (Loose.bigr _ _ _ (Loose.bigr _ _ _ h))) (Nat.le_succ _)
  · unfold Gate42.rD E
    exact Nat.le_trans (Loose.bigl 32 _ _ (Loose.bigr _ _ _ h)) (Nat.le_succ _)

theorem cache_step (m : M) (c : Cmd) (t : m.t = 0) (h : 32 ≤ m.h)
    (p : m.p+arg c ≤ 5) :
    (step m c).t = 0 ∧ (step m c).p ≤ m.p + arg c ∧
    (32 ≤ m.s.headD 0 → 32 ≤ (step m c).h) := by
  cases c with
  | man a => exact ⟨t,Nat.le_refl _,id⟩
  | mode a =>
    change m.p+a ≤ 5 at p
    have b := lower (m.p+a) 0 5 0 (by omega) (by omega)
    have lim : pair 5 0 = 15 := rfl
    have ne : m.h ≠ E m.t (m.p+a) := by
      rw [t,E,I]
      omega
    exact ⟨ite_eq_right ne,Nat.zero_le _,id⟩
  | ax a k => exact ⟨rfl,Nat.zero_le _,fun _ => (fresh_cache _ _ _ (by omega)).1⟩

theorem second_small {m : M} {x w r} (p : Ends m x w r)
    (hx : x < 5) (t : m.t=0) (h : 32 ≤ m.h) (b : m.p + x ≤ 5) :
    (run m w).t = 0 := by
  have y : tail x < 2 := tail_cap (a:=2) (by exact hx)
  have u := half (tail x)
  have g := budget_fetch x
  have z : (fetch x).2 = 0 := by
    rw [fetch_rest]
    change tail (tail x) = 0
    omega
  have ct := (cache_step m (fetch x).1 t h (by have := budget_le x; have := half x; omega)).1
  cases p with
  | last => exact ct
  | more _ p => rw [run,zero_cursor p z,ct]

theorem tiny {m : M} {x w r} (p : Ends m x w r)
    (hx : x < 128) (t : m.t=0) (v : m.p=0)
    (h : 32 ≤ m.h) (h' : 32 ≤ m.s.headD 0) :
    (run m w).t = 0 := by
  have f : tail x < 15 := tail_cap (by change x < 135;omega)
  have y : tail (tail x) < 5 := tail_cap (by change tail x < 20;omega)
  have a : budget x < 6 := budget_bound (by change tail x < 21;omega)
  have g := budget_fetch x
  obtain ⟨ct,cp,ch⟩ := cache_step m (fetch x).1 t h (by omega)
  cases p with
  | last => exact ct
  | more _ p =>
    rw [run]
    exact second_small p (by rw [fetch_rest];exact y) ct (ch h') (by omega)
end Ranked133
