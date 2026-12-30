import Bridge
import CascadeSelector
namespace Fresh
open CountUp (I E)
open Cascade (fst snd smaller unI unE)
def mirror (n : Nat) : Nat :=
 if _p : 0<n then
  if n%2=0 then I (mirror (snd n)) (mirror (fst n))
  else E (mirror (snd n)) (mirror (fst n))
 else 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem mz : mirror 0=0 := by rw [mirror];rfl
theorem mo : mirror 1=1 := by
  rw [mirror,dite_eq_left (by decide),ite_eq_right (by decide)]
  change E (mirror 0) (mirror 0)=1
  rw [mz];rfl
theorem mi (x y) : mirror (I x y) = I (mirror y) (mirror x) := by
 have ⟨p,q,n⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   simp only [show I 0 0=0 by rfl,mz]
 · rw [mirror,dite_eq_left (by omega),ite_eq_left n,p,q]
theorem me (x y) : mirror (E x y) = E (mirror y) (mirror x) := by
 have ⟨p,q,n⟩ := unE x y
 rw [mirror,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]
theorem inv (n : Nat) : mirror (mirror n) = n := by
 by_cases p : 0<n
 · have z : I (fst n) (snd n) = 2 * (n/2) := by
      unfold I fst snd
      rw [CountUp.pair_unpair]
   have a := inv (fst n)
   have b := inv (snd n)
   conv => lhs;arg 1;rw [mirror,dite_eq_left p]
   split
   · rw [mi,a,b];omega
   · rw [me,a,b];unfold E;omega
 · have := Nat.eq_zero_of_not_pos p
   subst n
   simp only [mz]
termination_by n
decreasing_by all_goals first | exact (smaller n p).1 | exact (smaller n p).2
theorem mp {n} (g : 0<n) : 0<mirror n := by
 by_cases h : 0<mirror n
 · exact h
 have q : mirror n=0 := by omega
 have f := inv n
 rw [q] at f
 rw [mz] at f
 exact (Nat.ne_of_gt g f.symm).elim
def wh (y x) := E x y
def tag (x) := wh x 0
def constF (x) := I 0 (tag x)
def tst (x y) := I (tag x) y
def deep (x y) := tst (I x (wh y x)) (I y (wh y x))
structure Raw (r : Nat → Nat → Prop) : Prop where
 k : ∀ x u, 0<x → 0<u → r (I (constF x) u) x
 l : ∀ x y u, 0<x → r (I (tst x y) (I u x)) (I (deep x y) (I u y))
 g : ∀ x c b, 0<x → r (I (I c (tag x)) (I b x)) (I (I (I (I 0 1) c) b) x)
 d : ∀ x y u, 0<x → r y x → r (I (tst x y) u) u
 f : ∀ x y u, 0<y → r x y → r (I x u) (I y u)
 e : ∀ x y u, 0<u → r x u → r x y → r y u
def tr (r : Nat → Nat → Prop) (x y) := r (mirror x) (mirror y)
theorem fromRaw {r} (v : Raw r) : Rules (tr r) := by
 constructor
 · intro x u p q
   simp only [tr,Cascade.K,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.k _ _ (mp p) (mp q)
 · intro x y u p
   simp only [tr,Cascade.look,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.l _ _ _ (mp p)
 · intro x c b p
   simp only [tr,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz,mo]
   exact v.g _ _ _ (mp p)
 · intro x y u p f
   simp only [tr,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.d _ _ _ (mp p) f
 · intro x y u p f
   simp only [tr,Cascade.a_eq,mi]
   exact v.f _ _ _ (mp p) f
 · intro x y u q f g
   exact v.e _ _ _ (mp q) f g
theorem toRaw {r} (v : Rules r) : Raw (tr r) := by
 constructor
 · intro x u p q
   have z := v.k _ (mirror u) (mp p) (mp q)
   simp only [tr,constF,tag,wh,mi,me,mz]
   simpa only [Cascade.K,Cascade.H,Cascade.h_eq,Cascade.a_eq] using z
 · intro x y u p
   have z := v.l _ (mirror y) (mirror u) (mp p)
   simp only [tr,deep,tst,tag,wh,mi,me,mz]
   simpa only [Cascade.look,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq] using z
 · intro x c b p
   have z := v.g _ (mirror c) (mirror b) (mp p)
   simp only [tr,tag,wh,mi,me,mz,mo]
   simpa only [Cascade.H,Cascade.h_eq,Cascade.a_eq] using z
 · intro x y u p f
   have z := v.d _ _ (mirror u) (mp p) f
   simp only [tr,tst,tag,wh,mi,me,mz]
   simpa only [Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq] using z
 · intro x y u p f
   have z := v.f _ _ (mirror u) (mp p) f
   simp only [tr,mi]
   simpa only [Cascade.a_eq] using z
 · intro x y u q f g
   exact v.e _ _ _ (mp q) f g

variable {V : Type} (m : Cascade.Base V)
theorem canonical : Rules (fun x y => Cascade.value m x = Cascade.value m y) := by
 constructor
 · intro x u p q
   rw [Cascade.vap,Cascade.vk m x p,m.kprop]
 · intro x y u p
   exact (Cascade.numericLens m x y u p).symm
 · intro x c b p
   rw [Cascade.vap,Cascade.vap,Cascade.vh m x p,Cascade.vap,Cascade.vap,Cascade.vap,Cascade.vap,Cascade.vap,Cascade.vzero,Cascade.vone,m.abs]
 · intro x y u p f
   rw [Cascade.T,Cascade.vap,Cascade.vap,Cascade.vh m x p,f,m.yes]
 · intro x y u _ f
   rw [Cascade.vap,Cascade.vap,f]
 · intro x y u _ f g
   exact g.symm.trans f
#print axioms fromRaw
#print axioms toRaw
#print axioms canonical
end Fresh
