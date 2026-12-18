import Projection
namespace FixedFields
open CountUp (pair unpair left_le unpair_pair)
structure Player where
 residue : Nat → Nat
 small : ∀ x, residue x ≤ tail (tail x)
 clear : ∀ x, tail (tail x) + 2 ≤ (unpair x).1 → residue x = 0
def cursor (p : Player) (start : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => if n < start then n+1 else n+1+p.residue (cursor p start n)
variable (p : Player) (start : Nat)
theorem seed : cursor p start start = start := by
 cases start with
 | zero => rfl
 | succ n => rw [cursor,ite_eq_left (Nat.lt_succ_self _)]
theorem active {n} (h : start ≤ n) :
 cursor p start (n+1) = n+1+p.residue (cursor p start n) := by
 rw [cursor,ite_eq_right (by omega)]
theorem envelope (n) : n ≤ cursor p start n ∧ cursor p start n ≤ 2*n := by
 induction n with
 | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
 | succ n ih =>
   have := p.small (cursor p start n)
   have := half (cursor p start n)
   have := half (tail (cursor p start n))
   rw [cursor];split <;>omega

def Q (k) := pair (k+3) (pair 0 k)
theorem decodes (k) :
 (unpair (Q k)).1 = k+3 ∧ (unpair (tail (Q k))).1 = 0 ∧ tail (tail (Q k)) = k := by
 simp [Q,tail,unpair_pair]

theorem band {k x} (lo : pair (k+3+pair 0 k) 0 ≤ x) (hi : x ≤ Q k) : p.residue x = 0 := by
 have ⟨u,v⟩ := diagonal lo hi
 have w := highest (tail x) k v
 apply p.clear;omega

theorem quartic {k : Nat} (h : 3 ≤ k) : cursor p start (Q k) = Q k := by
 let a := k+3
 let b := pair 0 k
 let n := pair (a+b) 0
 have hb : a < b := by
   have := tri k
   have := Nat.mul_le_mul_left k (show 4 ≤ k+1 by omega)
   simp only [a,b,pair,Nat.zero_add]
   omega
 have nh : 0<n := Nat.lt_of_lt_of_le (show 0<a+b by omega) (left_le _ _)
 have hn : n+b = Q k := by simp [Q,n,a,b,pair]
 have init : cursor p start n ≤ n+b := by
   obtain ⟨u,hu⟩ : ∃ u, n=u+1 := ⟨n-1,by omega⟩
   have hx : cursor p start u ≤ 2*pair (a+b) 0 :=
     Nat.le_trans (envelope p start u).2 (Nat.mul_le_mul_left 2 (show u ≤ n by omega))
   have hr := Nat.le_trans (p.small _) (small_residue (a:=a) (b:=b) (by unfold a;omega) hb hx)
   rw [hu,cursor];split <;>omega
 have mid (i : Nat) (hi : i < b) : cursor p start (n+i+1) = n+i+1 := by
   induction i with
   | zero =>
     have hh := band p (k:=k) (envelope p start n).1 (by omega)
     rw [Nat.add_zero,cursor,hh,Nat.add_zero];simp
   | succ i ih =>
     have loH := ih (by omega)
     have hh := band p (k:=k) (show n ≤ cursor p start (n+i+1) by omega) (by omega)
     rw [← Nat.add_assoc n i 1,cursor,hh,Nat.add_zero];simp
 rw [←hn]
 have hh := mid (b-1) (by omega)
 rw [show n+(b-1)+1=n+b by omega] at hh
 exact hh
#print axioms quartic
#print axioms decodes
end FixedFields
