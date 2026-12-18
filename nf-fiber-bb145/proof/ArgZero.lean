import FiberRows
set_option maxHeartbeats 900000

namespace Gate42
open Cascade
open Loose (j pj)
open Fresh (tr mirror mi me mz mp)
local infixl:70 " ⋆ " => ap

/-- A raw zero is a valid argument, via its positive representative j.
    The two row instances here have b = 0. -/
theorem argZero {x : Nat} (p : 0 < x) :
    Eqn (Fresh.tr Gate42.rel) (x ⋆ 0) (x ⋆ j) := by
  let R := Fresh.tr Gate42.rel
  have v : Weak.Rules R := Weak.fromRaw Gate42.rows
  have stem : R 0 j := Weak.sym v pj (Weak.zerokey v)
  let u := recode false (mirror x)
  let a₀ := recode false (mirror j)
  have pj₀ : 0 < a₀ := recode_pos _ _ (mp pj)
  have lens0 : R (look j 0 ⋆ (x ⋆ 0)) (T j 0 ⋆ (x ⋆ j)) := by
    simp only [R,Fresh.tr,look,T,H,h_eq,a_eq,me,mi,mz,rel,encoded,
      recode_I,recode_zero,recode_tag,forward (mirror j) 0 (mp pj) (Nat.ne_of_gt (mp pj))]
    exact Gate42.get u 0 a₀ (rL u 0 a₀)
      pj₀ (by simp [chunk])
  have on0 : R (T j 0 ⋆ (x ⋆ j)) (x ⋆ j) := by
    simp only [R,Fresh.tr,T,H,h_eq,a_eq,me,mi,mz,rel,encoded,recode_I,recode_zero,recode_tag] at stem ⊢
    exact Generated.det (Gate42.get (CountUp.I u a₀) 0 a₀
      (rD (CountUp.I u a₀) 0 a₀) pj₀ (by simp [chunk])) stem
  have a := Weak.testLaw v (Weak.zfn v (show 0 < h 0 j from Nat.succ_pos _)) (pl 0 p)
  have b : Eqn R (T j 0 ⋆ (x ⋆ j)) (x ⋆ j) :=
    ⟨pl _ (pl _ (ph j)), pl _ p,on0⟩
  exact Weak.cat v (Weak.rev v a)
    (Weak.cat v ⟨a.pos,b.pos,lens0⟩ b)


theorem jj : Eqn (Fresh.tr Gate42.rel) (j ⋆ j) j := by
  let R := Fresh.tr Gate42.rel
  have v : Weak.Rules R := Weak.fromRaw Gate42.rows
  have stem : R 0 j := Weak.sym v pj (Weak.zerokey v)
  let u := (0 : Nat)
  let a₀ := recode false (mirror j)
  have pj₀ : 0 < a₀ := recode_pos _ _ (mp pj)
  have lens0 : R (look j 0 ⋆ (0 ⋆ 0)) (T j 0 ⋆ (0 ⋆ j)) := by
    simp only [R,Fresh.tr,look,T,H,h_eq,a_eq,me,mi,mz,rel,encoded,
      recode_I,recode_zero,recode_tag,forward (mirror j) 0 (mp pj) (Nat.ne_of_gt (mp pj))]
    exact Gate42.get u 0 a₀ (rL u 0 a₀)
      pj₀ (by simp [chunk])
  have on0 : R (T j 0 ⋆ (0 ⋆ j)) (0 ⋆ j) := by
    simp only [R,Fresh.tr,T,H,h_eq,a_eq,me,mi,mz,rel,encoded,recode_I,recode_zero,recode_tag] at stem ⊢
    exact Generated.det (Gate42.get (CountUp.I u a₀) 0 a₀
      (rD (CountUp.I u a₀) 0 a₀) pj₀ (by simp [chunk])) stem

  have a := Weak.zfn v (show 0 < h 0 j from Nat.succ_pos _)
  have b : R (look j 0 ⋆ (0 ⋆ 0)) 0 := v.d _ _ 0 a.right a.pos a.rel (Weak.rev v a).rel
  have c : Eqn R (look j 0 ⋆ (0 ⋆ 0)) j := by
    have pos := pl (0 ⋆ 0) (lookpos j 0)
    have a0 : R 0 (look j 0 ⋆ (0 ⋆ 0)) := Weak.sym v pos b
    refine ⟨pos,pj,?_⟩
    simp only [R,Fresh.tr,mz,rel,encoded,recode_zero] at a0 stem ⊢
    exact Generated.det (Generated.det (Gate42.get 0 (recode false (mirror (look j 0 ⋆ (0 ⋆ 0)))) a₀ (rX 0 (recode false (mirror (look j 0 ⋆ (0 ⋆ 0)))) a₀) pj₀ (by simp [chunk])) a0) stem
  have d : Eqn R (T j 0 ⋆ (0 ⋆ j)) j :=
    ⟨pl _ (pl _ (ph j)),pj,v.e _ _ _ c.pos pj c.rel lens0⟩
  exact Weak.cat v (Weak.rev v (Weak.zfn v pj))
    (Weak.cat v (Weak.rev v ⟨d.pos,pr _ pj,on0⟩) d)
#print axioms jj
end Gate42
