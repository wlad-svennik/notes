import Store133
import Padding142
import Crossing142
namespace Ranked133
open CountUp (pair unpair)
open FixedFields (tail half Q highest)
open TenMachines.Crossing (Run Bounds)
set_option maxHeartbeats 2000000

/-- n+1 is the sentinel. x is the input cursor, p the carried parameter. -/
structure Epoch where
  n : Nat
  x : Nat
  p : Nat

namespace Epoch

def script (e : Epoch) := (play (seed e.p) e.x).1
def residue (e : Epoch) := (play (seed e.p) e.x).2
def finalReg (e : Epoch) := run (seed e.p) e.script
def next (e : Epoch) : Epoch :=
  ⟨e.n+1+e.finalReg.t,e.n+1+e.residue,e.finalReg.p⟩
def entry (e : Epoch) : Port133.State := ⟨regs e.n (seed e.p),e.x⟩

theorem correct (e : Epoch) : Ends (seed e.p) e.x e.script e.residue :=
  valid _ _

theorem positive (e : Epoch) : 0 < e.script.length := by
  have a {m x w r} (h : Ends m x w r) : 0 < w.length := by cases h <;> simp
  exact a e.correct

theorem single (e : Epoch) :
    let a := Port133.walk e.entry e.script.length
    (a.1=true ↔ Hit (seed e.p) e.script) ∧ a.2=e.next.entry :=
  walking e.correct e.n

theorem cap (e : Epoch) : e.finalReg.t ≤ tail (tail e.x) :=
  first_bound e.correct

theorem envelope (e : Epoch) (h : e.x ≤ 2*e.n) : e.next.x ≤ 2*e.next.n := by
  have := e.correct.twice
  have := half e.x
  have := half (tail e.x)
  simp only [next]
  omega

def seq (b : Nat) : Nat → Epoch
  | 0 => ⟨b,b,0⟩
  | i+1 => (seq b i).next

def track (b : Nat) : Run where
  n i := (seq b i).n
  w i := (seq b i).x
  r i := (seq b i).residue
  t i := (seq b i).finalReg.t
  nextN _ := rfl
  nextW _ := rfl

theorem inside (b i : Nat) : (seq b i).x ≤ 2*(seq b i).n := by
  induction i with
  | zero => simp only [seq];omega
  | succ i ih => exact (seq b i).envelope ih

theorem scale (a b : Nat) : 2*pair a b ≤ pair 0 (2*(a+b)) := by
  have m : 2*((a+b)*(a+b+1)) ≤ (2*(a+b))*(2*(a+b)+1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold pair
  rw [Nat.zero_add]
  omega

theorem range_bound {k x : Nat} (hk : 128 ≤ k) (hx : x ≤ 2*Q k) :
    tail (tail x) ≤ 3*k := by
  have e := highest x _ (Nat.le_trans hx (scale (k+3) (pair 0 k)))
  apply highest
  have g : 2*(k+3+pair 0 k) ≤ pair 0 (3*k) := by
    unfold pair
    simp only [Nat.zero_add]
    rw [show 3*k*(3*k+1) = 9*(k*k)+3*k by grind, Nat.mul_add k k, Nat.mul_one]
    have := Nat.mul_le_mul_left k (show 2 ≤ k by omega)
    omega
  exact Nat.le_trans e g

theorem width {k : Nat} (hk : 128 ≤ k) : 4*(3*k)+4 ≤ pair 0 k := by
  have := Nat.mul_le_mul_left k (show 24 ≤ k+1 by omega)
  unfold pair
  rw [Nat.zero_add]
  omega

theorem bounds (b k : Nat) (g : Guard k) :
    Bounds (track b) (Q k) (pair 0 k) (3*k) := by
  have wid := width g.height
  refine ⟨CountUp.right_le _ _,wid,?_,?_,?_,?_⟩
  · intro i h
    change (seq b i).n ≤ Q k at h
    have lim := range_bound (x:=(seq b i).x) g.height (by have := inside b i;omega)
    exact ⟨Nat.le_trans (seq b i).correct.twice lim,Nat.le_trans (seq b i).cap lim⟩
  · intro i lo hi
    let x := (track b).w i
    have lower : pair (k+3+pair 0 k) 0 ≤ x := by
      have eq : pair (k+3+pair 0 k) 0 + pair 0 k = Q k := by simp [Q,pair]
      unfold x
      omega
    obtain ⟨u,v⟩ := FixedFields.diagonal lower hi
    have := highest (tail x) k v
    apply clear (seq b i).correct
    change tail (tail x)+2 ≤ (unpair x).1
    omega
  · intro i lo hi h
    have eq : (seq b i).x = Q k - (Q k - (track b).w i) :=
      (Nat.sub_sub_self (Nat.le_of_lt hi)).symm
    have p := (seq b i).correct
    rw [eq] at p
    exact loaded (by omega) h g.height g.small p
  · intro i lo hi h
    have eq : (seq b i).x = Q k - (Q k - (track b).w i) :=
      (Nat.sub_sub_self (Nat.le_of_lt hi)).symm
    have p := (seq b i).correct
    rw [eq] at p
    exact large_load g h (by omega) p
end Epoch
end Ranked133
