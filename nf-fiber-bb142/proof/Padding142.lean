import Shift142
import TinyCache142
import Bands133
namespace Ranked133
open CountUp (pair unpair right_le left_le)
open FixedFields (tail half)
set_option maxHeartbeats 2000000

def Small (x : Nat) : Prop := ∀ {d : Nat} {m : M} {w r}, 0 < d → d ≤ 128 →
  x-d ≤ m.s.length → Ends m (x-d) w r → (run m w).t = 0

/-- A last AX puts two large entries in front of the stack. -/
def anchor : Nat := put (.ax 0 63) 128

theorem small_anchor : Small anchor := by
  intro d m w r hd h _ p
  have e := shifted 65 0 128 d h
  rw [show 65+d=63+d+2 by omega,decode] at e
  obtain ⟨v,rfl,q⟩ := p.ax e
  have hi := fresh_cache m (0+d) (63+d) (by omega)
  rw [run]
  exact tiny q (by omega) rfl rfl hi.1 hi.2

theorem Small.extend {y : Nat} (g : Small y) (hy : 128 ≤ y) (c : Cmd) :
    Small (put c y) := by
  intro d m w r hd h size p
  have f := shifted (tag c) (arg c) y d (by omega)
  rw [← encoding] at f
  have big := bigAt (t:=y) (by omega) [c]
  change 1+y ≤ put c y at big
  have ne : m.s ≠ [] := by intro e; rw [e,List.length_nil] at size;omega
  obtain ⟨v,rfl,q⟩ := p.peel f (noempty ne _)
  have cost := drop_le m (decode (tag c+d) (arg c+d))
  rw [run]
  exact g hd h (by omega) q

structure Guard (x : Nat) : Prop where
  height : 128 ≤ x
  small : Small x
  large : Large x

theorem guard_anchor : Guard anchor := by
  have tr : Large 128 := by intro d m w r hd le;omega
  exact ⟨by decide,small_anchor,tr.extend (f:=65) (a:=0) (by decide) (by decide)⟩

theorem Guard.extend {x : Nat} (g : Guard x) {c : Cmd}
    (ht : tag c ≤ x) (ha : arg c ≤ x) : Guard (put c x) := by
  have l := right_le (arg c) x
  have b : Large (pair (tag c) (pair (arg c) x)) := Large.extend g.large (Nat.le_trans ht l) ha
  rw [← encoding] at b
  have e := right_le (tag c) (pair (arg c) x)
  rw [← encoding] at e
  exact ⟨Nat.le_trans g.height (Nat.le_trans l e),Small.extend g.small g.height c,b⟩

theorem padding (n : Nat) : ∃ z, Guard z ∧ n ≤ z := by
  induction n with
  | zero => exact ⟨_,guard_anchor,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x,g,h⟩ := ih
    have a := g.height
    have t := bigAt (t:=x) (by omega) [.ax 0 0]
    change 1+x ≤ put (.ax 0 0) x at t
    exact ⟨_,g.extend (c:=.ax 0 0) (by change 2 ≤ x;omega) (Nat.zero_le _),by omega⟩

theorem padded (u : Word) (n : Nat) :
    ∃ z, Guard (serialAt z u) ∧ n ≤ serialAt z u ∧ 128 ≤ z := by
  induction u generalizing n with
  | nil =>
    obtain ⟨z,g,h⟩ := padding n
    exact ⟨z,g,h,g.height⟩
  | cons c u ih =>
    obtain ⟨z,g,h,l⟩ := ih (n+tag c+arg c)
    have e := g.extend (c:=c) (by omega) (by omega)
    have hi := right_le (tag c) (pair (arg c) (serialAt z u))
    rw [← encoding] at hi
    have := right_le (arg c) (serialAt z u)
    exact ⟨z,e,by rw [serialAt];omega,l⟩

/-- Sufficient space after the shifted loading command, independently of
the old parameter and the contents of the list. -/
theorem loaded {k d : Nat} {m : M} {w r} (hd : 0 < d) (h : d ≤ 128) (hk : 128 ≤ k)
    (g : Small k) (p : Ends m (FixedFields.Q k-d) w r) : (run m w).t = 0 := by
  have e := shifted (k+3) 0 k d (by omega)
  rw [show k+3+d = k+1+d+2 by omega,decode] at e
  obtain ⟨v,rfl,q⟩ := p.ax e
  rw [run]
  exact g hd h (by rw [axlen];omega) q

/-- On the loading command only the tag must absorb the shift. An
arbitrary parameter may arrive from the preceding epoch. -/
theorem large_load {k d : Nat} {m : M} {w r} (g : Guard k) (h : 128 < d)
    (le : d ≤ pair 0 k) (p : Ends m (FixedFields.Q k-d) w r) :
    4*(1+(run m w).t) ≤ d := by
  by_cases hy : d ≤ k
  · have e := shifted (k+3) 0 k d hy
    rw [show k+3+d=k+1+d+2 by omega,decode] at e
    obtain ⟨v,rfl,q⟩ := p.ax e
    rw [run]
    exact g.large h hy rfl rfl q
  · let z := pair 0 k-d
    have e : fetch (FixedFields.Q k-d) =
        (.ax (unpair z).1 (k+1+d),tail z) := by
      rw [FixedFields.Q,shift_pair _ _ _ le,show k+3+d=k+1+d+2 by omega]
      change fetch (pair _ z) = _
      rw [fetch,CountUp.unpair_pair]
      rfl
    obtain ⟨v,rfl,q⟩ := p.ax e
    rw [run]
    have bound : tail z < 2*d := low_tail (Nat.zero_le _) (by omega)
    exact short_jump q rfl rfl h (by have := half (tail z);omega)

theorem deliverAt {m : M} {u w : Word} {r k z : Nat} (h : k = serialAt z u)
    (hz : 128 ≤ z) (p : Ends m (FixedFields.Q k) w r) :
    ∃ v, w = load k :: (u ++ v) := by
  have e : fetch (FixedFields.Q k) = (load k,k) := by rw [← exact_code,fetch_put]
  obtain ⟨v,rfl,q⟩ := p.peel e rfl
  have ht := bigAt (t:=z) (by omega) u
  have len : u.length ≤ (step m (load k)).s.length := by rw [load,axlen];omega
  rw [h] at q len ⊢
  obtain ⟨v',rfl⟩ := frontAt q len
  exact ⟨_,rfl⟩
end Ranked133
