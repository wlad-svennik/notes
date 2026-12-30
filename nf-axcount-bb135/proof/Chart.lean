import Gate42
namespace Chart
open Cascade (fst snd smaller unI unE)
open CountUp (I E)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def oddTerm (x y : Nat) : Nat :=
 if x = 0 then E 0 y
 else E (snd (fst x)) (snd x)

def recode (n : Nat) : Nat :=
 if _p : 0<n then
   if n%2=0 then I (recode (fst n)) (recode (snd n))
   else oddTerm (recode (fst n)) (recode (snd n))
 else 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem recode_zero : recode 0 = 0 := by rw [recode];rfl

theorem recode_I (x y) :
    recode (I x y) = I (recode x) (recode y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   simp only [show I 0 0=0 by rfl,recode_zero]
 · rw [recode,dite_eq_left (by omega),ite_eq_left e,p,q]

theorem recode_E (x y) :
    recode (E x y) = oddTerm (recode x) (recode y) := by
 have ⟨p,q,e⟩ := unE x y
 rw [recode,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]

theorem recode_pos (n) (p : 0<n) : 0 < recode n := by
 rw [recode,dite_eq_left p]
 split
 · by_cases a : 0<fst n
   · exact Nat.zero_lt_of_lt (Tiny.left _ (recode_pos _ a))
   by_cases b : 0<snd n
   · exact Nat.zero_lt_of_lt (Tiny.right _ (recode_pos _ b))
   have eq : CountUp.pair (snd n) (fst n) = n/2 := CountUp.pair_unpair _
   rw [Nat.eq_zero_of_not_pos a,Nat.eq_zero_of_not_pos b] at eq
   change 0 = n/2 at eq
   omega
 · unfold oddTerm
   split
   all_goals exact Nat.succ_pos _
termination_by n
decreasing_by all_goals first | exact (smaller n p).1 | exact (smaller n p).2

theorem recode_tag (x) : recode (E 0 x) = E 0 (recode x) := by
 rw [recode_E,recode_zero,oddTerm,ite_eq_left rfl]

theorem recode_one : recode 1 = 1 := by
 change recode (E 0 0) = E 0 0
 rw [recode_tag,recode_zero]

theorem backward (x y u) :
 recode (E (I (E 0 x) y) u) = E (recode x) (recode y) := by
 have pos : 0<I (E 0 x) y := Nat.zero_lt_of_lt (Tiny.left _ (Nat.succ_pos _))
 rw [recode_E,oddTerm,ite_eq_right (Nat.ne_of_gt (recode_pos _ pos)),
    recode_I,recode_tag,(unI _ _).1,(unI _ _).2.1,(unE _ _).2.1]


structure System (V : Type) where
 a : Cascade.Algebra V
 J : V
 F : V
 fix : a.f J J = J
 sep : J ≠ F
 extract : ∀ x, a.f J (a.row x) = a.k x
 nameG : a.f F F = a.gen
 cancel : ∀ x, a.f (a.f F (a.f F x)) J = a.f F x
 w : V → V → V
 witness : ∀ x y, a.f x (w x y) = a.f y (w x y) → x = y

variable {V : Type} (m : System V)
local infixl:70 " ⋆ " => m.a.f
def eval (n : Nat) : V :=
 if _p : 0<n then
  if n=1 then m.F
  else if n%2=0 then m.a.f (eval (fst n)) (eval (snd n))
  else if fst n=0 then m.a.row (eval (snd n))
  else m.w (eval (snd n)) (eval (fst n))
 else m.J
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2
theorem vz : eval m 0=m.J := by rw [eval];rfl
theorem vo : eval m 1=m.F := by rw [eval];rfl
theorem va (x y : Nat) : eval m (I x y) = m.a.f (eval m x) (eval m y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have l := CountUp.le_left x y
   have r := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   change eval m 0 = _
   rw [vz,m.fix]
 · rw [eval,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left e,p,q]
theorem vw (x y : Nat) (p : 0<x) : eval m (E x y)=m.w (eval m y) (eval m x) := by
 have ⟨a,b,c⟩ := unE x y
 have g := CountUp.le_left x y
 have f : 1 < E x y := by unfold E;omega
 rw [eval,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),a,b,ite_eq_right (by omega)]
theorem vh (x : Nat) (p : 0<x) : eval m (E 0 x)=m.a.row (eval m x) := by
 have ⟨a,b,c⟩ := unE 0 x
 have g := CountUp.le_right 0 x
 have f : 1 < E 0 x := by unfold E;omega
 rw [eval,dite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),a,b,ite_eq_left rfl]

def val (x) := eval m (recode x)
def R (x y) := val m x = val m y
theorem app (x y) : val m (I x y) = val m x ⋆ val m y := by
 simp only [val,recode_I,va]
theorem tag (x) (p : 0<x) : val m (E 0 x) = m.a.row (val m x) := by
 unfold val
 rw [recode_tag,vh m _ (recode_pos _ p)]
theorem zero : val m 0=m.J := by rw [val,recode_zero,vz]
theorem one : val m 1=m.F := by rw [val,recode_one,vo]
theorem look (a b c) (p : 0<c) : val m (E (I (E 0 c) b) a) = m.w (val m b) (val m c) := by
 unfold val
 rw [backward,vw m _ _ (recode_pos _ p)]
open Gate42 Tiny
theorem lens (a b c) (p : 0<c) : ev (R m) (rL a b c) := by
 let w := E (I (E 0 c) b) a
 have pw : 0<w := Nat.succ_pos _
 have pc : 0<I c w := Nat.zero_lt_of_lt (Tiny.right _ pw)
 have pb : 0<I b w := Nat.zero_lt_of_lt (Tiny.right _ pw)
 dsimp only [w] at pc pb
 simp only [rL,Tiny.atom,R,app,tag m c p,tag m _ pc,tag m _ pb,look m a b c p]
 by_cases q : val m b = val m c
 · rw [q]; simp only [Cascade.Algebra.row,m.a.diag]
 · have f := mt (m.witness _ _) q
   simp only [Cascade.Algebra.row,m.a.off _ _ (Ne.symm q),m.a.off _ _ (Ne.symm f),m.a.off _ _ f]

theorem valid {z} (h : Generated z) : ev (R m) z := by
 induction h with
 | zero => exact (atom _ 0 0).mpr rfl
 | det _ _ f h => exact Tiny.mp _ f h
 | row a b c n p q =>
   have inner (z) (g : z ∈ chunk a b c) : ev (R m) z := by
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl|rfl)
     · simp only [rG,atom,R,app,tag m c p,one,zero,m.nameG,m.a.action]
     · simp only [rD,arrow,atom,R,app,tag m c p]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left b (show 0<E 0 c from Nat.succ_pos _))))),?_⟩
       intro eq
       rw [eq];exact m.a.diag _ _
     · simp only [rK,atom,R,app,zero,tag m c p,m.extract,m.a.ka]
     · simp only [rU,atom,R,app,zero,one,m.cancel]
     · simp only [rF,arrow,atom,R,app]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.right a p)),?_⟩
       exact fun eq => congrArg (fun x => m.a.f x (val m c)) eq
     · exact lens m a b c p
   unfold kept at q
   split at q
   · exact inner _ q
   · rcases List.mem_cons.mp q with e|e
     · subst n
       simp only [rX,arrow,atom,R]
       have t := Tiny.right b p
       exact ⟨Tiny.gt _ t,fun g => ⟨t,fun f => g.symm.trans f⟩⟩
     · exact inner _ e

theorem upper (a : Cascade.Algebra V) (J F : V)
    (fix : a.f J J = J) (distinct : J ≠ F)
    (extract : ∀ x, a.f J (a.row x) = a.k x)
    (nameG : a.f F F = a.gen)
    (can : ∀ x, a.f (a.f F (a.f F x)) J = a.f F x) : ¬Gate42.Generated 2 := by
  obtain ⟨sep,hs⟩ := a.choice_w
  let m : System V := ⟨a,J,F,fix,distinct,extract,nameG,can,sep,hs⟩
  intro h
  have bad := (Tiny.atom (R m) 0 1).mp (valid m h)
  exact distinct ((zero m).symm.trans (bad.trans (one m)))

#print axioms upper
end Chart
