import LooseBridge
import Formula
namespace Loose
open CountUp (I E)
open Fresh (constF tag tst deep wh tr mirror me mi mz mo mp)
def fork (r : Nat → Nat → Prop) (x y u) :=
 edge r (I (tst x y) (I u x)) (I (deep x y) (I u y)) ∨
 edge r (I (tst x y) (I u y)) (I (deep x y) (I u x))
structure Raw (r : Nat → Nat → Prop) : Prop where
 k : ∀ x u, 0<x → 0<u → edge r (I (constF x) u) x
 l : ∀ x y u, 0<x → 0<y → 0<u → fork r x y u
 g : ∀ x c b, 0<x → 0<c → edge r (I (I c (tag x)) (I b x)) (I (I (I (I 0 1) c) b) x)
 d : ∀ x y u, 0<x → 0<y → r y x → r x y → r (I (tst x y) u) u
 f : ∀ x y u, 0<y → r x y → r y x → edge r (I x u) (I y u)
 e : ∀ x y u, 0<x → 0<u → r x u → r x y → r y u

theorem fromRaw {r} (v : Raw r) : Rules (tr r) := by
 constructor
 · intro x u p q
   simp only [edge,tr,Cascade.K,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.k _ _ (mp p) (mp q)
 · intro x y u p q t
   simp only [gate,edge,tr,Cascade.look,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.l _ _ _ (mp p) (mp q) (mp t)
 · intro x c b p q
   simp only [edge,tr,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz,mo]
   exact v.g _ _ _ (mp p) (mp q)
 · intro x y u p q f g
   simp only [tr,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.d _ _ _ (mp p) (mp q) f g
 · intro x y u p f g
   simp only [edge,tr,Cascade.a_eq,mi]
   exact v.f _ _ _ (mp p) f g
 · intro x y u p q f g
   exact v.e _ _ _ (mp p) (mp q) f g

theorem finite {r} (v : Raw r) (n : ¬r 0 1) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 := by
 apply projected (fromRaw v) _ l
 unfold tr
 rw [mz,mo]
 exact n

variable {V : Type} (m : Cascade.Base V)
def val (x : Nat) := Cascade.value m (mirror x)
def truth (x y) := val m x = val m y
theorem leftGate (x y u) (p : 0<x) :
 truth m (I (tst x y) (I u x)) (I (deep x y) (I u y)) :=
 (Fresh.toRaw (Fresh.canonical m)).l x y u p
theorem rightGate (x y u) (p : 0<x) :
 truth m (I (tst x y) (I u y)) (I (deep x y) (I u x)) := by
 unfold truth val
 simp only [tst,tag,wh,deep,mi,me,mz]
 simp only [← Cascade.a_eq,← Cascade.h_eq]
 have q := mp p
 have hh (z) : Cascade.h z 0 = Cascade.H z := rfl
 simp only [hh]
 simp only [Cascade.vap,Cascade.vh m _ q,Cascade.vh m _ (Cascade.pl _ q),Cascade.vw m _ _ q]
 by_cases eq : Cascade.value m (mirror y) = Cascade.value m (mirror x)
 · rw [eq,m.yes,m.yes]
 · have g := mt (m.witness _ _) eq
   rw [m.off _ _ (Ne.symm eq),m.off _ _ (Ne.symm g)]
theorem konst (x u) (p : 0<x) :
 truth m (I (constF x) u) x := by
 unfold truth val
 simp only [constF,tag,wh,mi,me,mz]
 simp only [← Cascade.a_eq,← Cascade.h_eq]
 change Cascade.value m (Cascade.ap (Cascade.K (mirror x)) (mirror u)) = _
 rw [Cascade.vap,Cascade.vk m _ (mp p),m.kprop]
theorem canon : Fresh.Raw (truth m) := Fresh.toRaw (Fresh.canonical m)
theorem reject : ¬truth m 0 1 := by
 unfold truth val
 rw [mz,mo,Cascade.vzero,Cascade.vone]
 exact m.sep
#print axioms finite
#print axioms rightGate
end Loose

namespace Loose
open CountUp (I E)
open Fresh (constF tag tst deep wh tr mirror me mi mz mo mp)
structure Model (r : Nat → Nat → Prop) : Prop extends Fresh.Raw r where
 refl : ∀ x, r x x
 sym : ∀ {x y}, r x y → r y x
 cat : ∀ {x y z}, r x y → r y z → r x z
 konst : ∀ x u, 0<x → r (I (constF x) u) x
 other : ∀ x y u, 0<x → r (I (tst x y) (I u y)) (I (deep x y) (I u x))
theorem top : Model (fun _ _ => True) := by
 constructor
 · constructor <;> intros <;> trivial
 all_goals intros;trivial
theorem real {V : Type} (m : Cascade.Base V) : Model (truth m) where
 toRaw := canon m
 refl _ := rfl
 sym h := Eq.symm h
 cat g h := Eq.trans g h
 konst := konst m
 other := rightGate m
theorem termB (x y z : Nat) : x ≤ I y z → x ≤ E y z :=
 fun h => Nat.le_trans h (Nat.le_succ _)
theorem bigl (x y z) (p : x ≤ y) : x ≤ I y z := by have := CountUp.le_left y z;omega
theorem bigr (x y z) (p : x ≤ z) : x ≤ I y z := by have := CountUp.le_right y z;omega
theorem compare (a b c) (p : c ≤ a) : c ≠ E a b := by
 have h := CountUp.le_left a b
 unfold E
 omega
end Loose
