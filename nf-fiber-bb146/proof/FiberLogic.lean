import FiberRows
namespace Fiber
open Cascade (fst snd smaller unI unE)
open CountUp (I E)
open Gate42 Tiny
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
noncomputable section

def test {V : Type} (f : V → V → V) (H : V → V) (j s t : V) : V :=
  f s (H (f s (f t j)))

def Single {V : Type} (f : V → V → V) (H : V → V) (j s w : V) : Prop :=
  ∀ x, f (f (H (f s (f w j))) (test f H j s (f s x))) (f s x) = f w (H x)

/-- An abstract applicative theory with one witness per selector. -/
structure System (V : Type) where
 f : V → V → V
 H : V → V
 J : V
 G : V
 fix : f J J = J
 sep : J ≠ G
 konst : ∀ x y, f (f J (H x)) y = x
 action : ∀ c t x, f (f (f G c) t) x = f (f c (H x)) (f t x)
 diag : ∀ x y, f (f (H x) x) y = y
 lens : ∀ b c, ∃ w, ∀ a, f (f (H (f c w)) (f b w)) (f a b) = f (f (H c) b) (f a c)
 read : ∀ s, ∃ w, Single f H J s w

variable {V : Type} (m : System V)
local infixl:70 " ⋆ " => m.f
def w (x y : V) := @ite _ (x=y) (Classical.propDecidable _) (m.read x).choose (m.lens x y).choose

theorem wk (b c a) :
 ((m.H (c ⋆ w m b c)) ⋆ (b ⋆ w m b c)) ⋆ (a ⋆ b) = (m.H c ⋆ b) ⋆ (a ⋆ c) := by
 by_cases h : b=c
 · subst c
   rw [m.diag,m.diag]
 · simp only [w,ite_eq_right h]
   exact (m.lens b c).choose_spec a

theorem selected (x) : Single m.f m.H m.J x (w m x x) := by
 simp only [w]
 exact (m.read x).choose_spec
def eval (n : Nat) : V :=
 if _p : 0<n then
  if n=1 then m.G
  else if n%2=0 then m.f (eval (fst n)) (eval (snd n))
  else if fst n=0 then m.H (eval (snd n))
  else w m (eval (snd n)) (eval (fst n))
 else m.J
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2
theorem vz : eval m 0=m.J := by rw [eval];rfl
theorem vo : eval m 1=m.G := by rw [eval];rfl
theorem va (x y : Nat) : eval m (I x y) = m.f (eval m x) (eval m y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have l := CountUp.le_left x y
   have r := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   change eval m 0 = _
   rw [vz,m.fix]
 · rw [eval,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left e,p,q]
theorem vw (x y : Nat) (p : 0<x) : eval m (E x y)=w m (eval m y) (eval m x) := by
 have ⟨a,b,c⟩ := unE x y
 have g := CountUp.le_left x y
 have f : 1 < E x y := by unfold E;omega
 rw [eval,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),a,b,ite_eq_right (by omega)]
theorem vh (x : Nat) (p : 0<x) : eval m (E 0 x)=m.H (eval m x) := by
 have ⟨a,b,c⟩ := unE 0 x
 have g := CountUp.le_right 0 x
 have f : 1 < E 0 x := by unfold E;omega
 rw [eval,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),a,b,ite_eq_left rfl]

def val (x) := eval m (recode true x)
def R (x y) := val m x = val m y
theorem app (x y) : val m (I x y) = val m x ⋆ val m y := by
 simp only [val,recode_I,va]
theorem tag (x) (p : 0<x) : val m (E 0 x) = m.H (val m x) := by
 unfold val
 rw [recode_tag,vh m _ (recode_pos true _ p)]
theorem zero : val m 0=m.J := by rw [val,recode_zero,vz]
theorem one : val m 1=m.G := by rw [val,recode_one,vo]
theorem deep (b c) (p : 0<c) : val m (E 1 (I b c)) = w m (val m b) (val m c) := by
 unfold val
 rw [backward c b p,vw m _ _ (recode_pos true _ p)]
theorem stem (a) (p : 0<a) : val m (E a 0) = w m (val m a) (val m a) := by
 unfold val
 rw [backDiag a p,vw m _ _ (recode_pos true _ p)]
theorem valid {z} (h : Generated z) : ev (R m) z := by
 induction h with
 | zero => exact (atom _ 0 0).mpr rfl
 | det _ _ f h => exact Tiny.mp _ f h
 | row a b c n p q =>
   have inner (z) (g : z ∈ chunk a b c) : ev (R m) z := by
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl|rfl)
     · simp only [rX,arrow,atom,R]
       have t := Tiny.right b p
       exact ⟨Tiny.gt _ t,fun g => ⟨t,fun f => g.symm.trans f⟩⟩
     · simp only [rG,atom,R,app,tag m c p,one,m.action]
     · simp only [rF,arrow,atom,R,app]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.right a p)),?_⟩
       exact fun eq => congrArg (fun x => m.f x (val m c)) eq
     · have pc := Nat.zero_lt_of_lt (Tiny.left (E 1 (I b c)) p)
       simp only [rL,atom,R,app,tag m c p,tag m _ pc,deep m b c p]
       exact wk m _ _ _
     · simp only [rD,arrow,atom,R,app,tag m c p]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left b (show 0<E 0 c from Nat.succ_pos _))))),?_⟩
       intro eq
       rw [eq];exact m.diag _ _
     · simp only [rK,atom,R,app,zero,tag m c p,m.konst]
   unfold kept at q
   split at q
   · exact inner _ q
   · rename_i h
     rcases List.mem_cons.mp q with e|e
     · subst n
       have pa := Nat.pos_of_ne_zero h
       have pd := Nat.zero_lt_of_lt (Tiny.left (I (E a 0) 0) pa)
       have pt := Nat.zero_lt_of_lt (Tiny.left (I (I a c) 0) pa)
       simp only [rS,atom,R,app,tag m c p,tag m _ pd,tag m _ pt,stem m a pa,zero]
       exact selected m (val m a) (val m c)
     · exact inner _ e

include m in
theorem upper : ¬Generated 2 := by
 intro h
 have bad := (Tiny.atom (R m) 0 1).mp (valid m h)
 exact m.sep ((zero m).symm.trans (bad.trans (one m)))
end
end Fiber
#print axioms Fiber.upper
