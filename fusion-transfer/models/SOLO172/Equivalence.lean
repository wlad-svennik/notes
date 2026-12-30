import Simple
import Upper

/- The distinguished projection tag is outside the range of the pairing
   operation. This permits changing the primitive evaluator there so that
   it fixes the chosen zero point, leaving all pair evaluations unchanged. -/
namespace PointModel
open RawModel Gate42
noncomputable section
open Classical
set_option maxHeartbeats 3000000
variable (n : ¬ Generated 2)

def base := tag n (mk n pt)
theorem different : base n ≠ mk n pt := by
  let A := model n
  intro e
  have h := A.strict A.one
  change A.H A.one = A.one at e
  rw [e] at h
  exact h e

theorem outside (i j : V n) : pr n i j ≠ base n := by
  intro h
  let A := model n
  have rd (v w : V n) : A.D j i (A.pair v w) = v := by
    change U n (pr n (pr n i j) (pr n v w)) = v
    rw [h]
    exact tag_read n _ v w
  by_cases e : j=i
  · subst j
    have cut (v w) : A.pair v w = v := by
      have t := rd v w
      unfold Measured.Algebra.D at t
      rwa [A.diagonal] at t
    obtain ⟨x,y,k⟩ := A.ne
    have e : A.code x x = A.code x y := (cut _ x).trans (cut _ y).symm
    exact k (by simpa only [A.snd] using congrArg A.read e)
  · obtain ⟨x,y,k⟩ := A.ne
    exact k ((rd x x).symm.trans ((off n j i e _ _).trans (rd y y)))

def modified (x : V n) := if x=base n then base n else ev n 0 x
theorem modifiedRep : rep n (modified n) := by
  obtain ⟨a,e⟩ := selector n (identity n) (constant n (base n)) (constant n (base n)) (represented n 0)
  refine ⟨a,fun x => ?_⟩
  rw [e]
  by_cases h : x=base n <;> simp [modified,h]
def realization : Upper.Realization where
  D := V n
  G := rep n
  z := base n
  w := mk n pt
  ne := different n
  P := pr n
  U := U n
  r := modified n
  goodU := represented n 1
  goodR := modifiedRep n
  rz := by simp only [modified,ite_true]
  comp := composition n
  fork := pairRep n
  pre := pref n
  R := R n
  H := H n
  d := d n
  Rdef := by
    intro s x
    rw [modified,ite_eq_right (outside n _ _)]
    rfl
  Hdef := fun _ => rfl
  ddef := fun _ _ _ => rfl
  diagonal := diagonal n
  collapse := fun v w _ h => reverseCollapse n v w h
  tag := tag_read n
  dist := dist n
  sample := by
    intro x
    obtain ⟨a,h⟩ := sample n x
    exact ⟨a,h.symm⟩
  code := by
    intro f h
    obtain ⟨k,t⟩ := storage n f h
    exact ⟨k,fun x => t _ ⟨x,rfl⟩⟩
  lower := fun x t => (lower n x t).symm
  quant := by
    intro f e
    obtain ⟨b,h⟩ := e
    refine ⟨ev n (Q b.val),represented n _,?_⟩
    intro x y
    simp only [← h]
    exact ordering n b x y

theorem model_iff : (¬ Generated 2) ↔ Nonempty Upper.Realization :=
  ⟨fun h => ⟨realization h⟩,fun ⟨m⟩ => m.no_two⟩
end
#print axioms different
#print axioms outside
#print axioms model_iff
end PointModel
