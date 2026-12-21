import Route
namespace Unary

def Prog (a b : Cell) : Prop :=
  ∀ p, ∃ n, 0 < n ∧ ∃ t, Boot.run n (lift a p) = lift b t

theorem Go.strict {a b : Cell} (g : Go a b) (h : a.q ≠ b.q) : Prog a b := by
  intro p
  obtain ⟨n,t,e⟩ := g p
  refine ⟨n,?_,t,e⟩
  cases n with
  | zero => exact (h (congrArg Boot.Ray.q e)).elim
  | succ n => omega

theorem Prog.thenGo {a b c : Cell} (g : Prog a b) (k : Go b c) : Prog a c := by
  intro p
  obtain ⟨n,hn,t,e⟩ := g p
  obtain ⟨m,u,f⟩ := k t
  exact ⟨n+m, by omega,u, by rw [Boot.add,e,f]⟩

theorem Go.thenProg {a b c : Cell} (g : Go a b) (k : Prog b c) : Prog a c := by
  intro p
  obtain ⟨n,t,e⟩ := g p
  obtain ⟨m,hm,u,f⟩ := k t
  exact ⟨n+m, by omega,u, by rw [Boot.add,e,f]⟩

theorem engine_progress (inc : Bool) (ps : List Nat) (h : ps.length < 8)
    (v : Nat) (vs : List Nat) (padding : Nat) (r : Bits) :
    Prog (lt (selector inc ps.length) (stored (ps ++ v::vs) padding) (i r))
      (rt (ret (works inc v))
        (stored (ps ++ after inc v::vs) (padding + (works inc v).toNat)) (i r)) := by
  apply (engine inc ps h v vs padding r).strict
  change selector inc ps.length ≠ ret (works inc v)
  unfold selector base ret
  split <;> split <;> omega

theorem absorbed {s : Boot.Ray} (h : s.q = @@STATES@@) (n : Nat) : Boot.run n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : Boot.step s = s := by simp [Boot.step,h]
    rw [Boot.run,this,ih]

theorem live_prefix {s : Boot.Ray} {n : Nat} (e : (Boot.run n s).q ≠ @@STATES@@)
    (m : Nat) (h : m ≤ n) : (Boot.run m s).q ≠ @@STATES@@ := by
  intro hf
  apply e
  rw [← Nat.add_sub_of_le h, Boot.add, absorbed hf]
  exact hf

-- A relation on arbitrary configurations, to include both gate and controller.
theorem simulation {A : Type} (rel : A → Cell → Prop) (next : A → A)
    (advance : ∀ x a, rel x a → ∃ b, Prog a b ∧ rel (next x) b)
    (live : ∀ x a, rel x a → a.q ≠ @@STATES@@) (x : A) (a : Cell) (init : rel x a)
    (p : Int) (time : Nat) : (Boot.run time (lift a p)).q ≠ @@STATES@@ := by
  suffices ∀ k : Nat, ∃ n, k ≤ n ∧ (Boot.run n (lift a p)).q ≠ @@STATES@@ by
    obtain ⟨n,h,t⟩ := this time
    exact live_prefix t time h
  intro k
  induction k generalizing x a p with
  | zero => exact ⟨0, Nat.le_refl _, live x a init⟩
  | succ k ih =>
    obtain ⟨b,hb,hx⟩ := advance x a init
    obtain ⟨m,hm,t,em⟩ := hb p
    obtain ⟨n,hn,en⟩ := ih _ _ hx t
    exact ⟨m+n,by omega,by rw [Boot.add, em]; exact en⟩

#print axioms engine_progress
#print axioms simulation
end Unary
