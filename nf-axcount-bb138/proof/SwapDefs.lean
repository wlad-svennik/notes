import CountField
import CompactNF
import CascadeSelector

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite

namespace CompactCount
noncomputable section
variable {V : Type} [SetStructure V]

private def nextD : SDef ![2,2] (fun _ _ v => Next (v 0) (v 1)) :=
  SDef.all (τ := ![2,2]) 1 ((SDef.mem 0 2).iff
    (SDef.ex 1 ((SDef.mem 0 2).and (SDef.ex 0
      ((SDef.mem 0 1).not.and (SDef.all 0
        ((SDef.mem 0 3).iff ((SDef.mem 0 2).or (SDef.eq 0 1)))))))))

private def raiseD : SDef ![2,3] (fun _ _ v => Raise (v 0) (v 1)) :=
  SDef.ex (τ := ![2,3]) 1 (SDef.ex 2 ((SDef.mem 1 2).and
    ((SDef.mem 0 3).and (SDef.all 1 ((SDef.mem 0 1).iff
      (SDef.ex 0 ((SDef.mem 0 3).and
        (SDef.all 0 ((SDef.mem 0 2).iff (SDef.eq 0 1))))))))))

namespace Swap
def Tag (q n x : V) : Prop := ∃ k, KR n k ∧ AppR q k x
def Lift (D D' q q' e z x y : V) : Prop :=
  (KR e x ∧ y = z) ∨ ∃ n r m d, n ∈ D ∧ r ∈ D' ∧ Raise n r ∧ Next r m ∧
    Tag q n d ∧ KR d x ∧ Tag q' m y
def Edge (D D' q q' e z x y : V) : Prop :=
  Lift D D' q q' e z x y ∨ Lift D D' q q' e z y x
def Good (p e x : V) : Prop := x=e ∨ ∃ k t, AppR p x k ∧ KR t k
def Act (D q e z p x y : V) : Prop :=
  ((x=e ∧ y=z) ∨ ∃ n m, n ∈ D ∧ Next n m ∧ Tag q n x ∧ Tag q m y) ∧ Good p e x
def Extend (R : V → V → Prop) (z x y : V) : Prop :=
  R x y ∨ ((¬∃ u, R x u) ∧ y=z)

private def tagD : SDef ![10,8,9] (fun _ _ v => Tag (v 0) (v 1) (v 2)) :=
  SDef.ex (τ := ![10,8,9]) 9 ((kD.comp ![2,0] 0).and (appD.comp ![1,0,3] 1))

private def liftD : SDef ![9,10,10,11,9,10,10,10] (fun _ _ v =>
    Lift (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) :=
  ((kD.comp (τ' := ![9,10,10,11,9,10,10,10]) ![4,6] 1).and (SDef.eq 7 5)).or
    (SDef.ex 8 (SDef.ex 9 (SDef.ex 9 (SDef.ex 9
      ((SDef.mem 3 4).and ((SDef.mem 2 5).and ((raiseD.comp ![3,2] 6).and
        ((nextD.comp ![2,1] 7).and ((tagD.comp ![6,3,0] 0).and
          ((kD.comp ![0,10] 1).and (tagD.comp ![7,1,11] 1)))))))))))

private def edgeD : SDef ![9,10,10,11,9,10,10,10] (fun _ _ v =>
    Edge (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) :=
  liftD.or (liftD.comp ![0,1,2,3,4,5,7,6] 0)

private def goodD : SDef ![11,10,10] (fun _ _ v => Good (v 0) (v 1) (v 2)) :=
  (SDef.eq (τ := ![11,10,10]) 2 1).or (SDef.ex 10 (SDef.ex 9
    ((appD.comp ![2,4,1] 2).and (kD.comp ![0,1] 1))))

private def actD : SDef ![10,11,10,10,11,10,10] (fun _ _ v =>
    Act (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) :=
  (((SDef.eq (τ := ![10,11,10,10,11,10,10]) 5 2).and (SDef.eq 6 3)).or
    (SDef.ex 9 (SDef.ex 9 ((SDef.mem 1 2).and
      ((nextD.comp ![1,0] 7).and ((tagD.comp ![3,1,7] 1).and
        (tagD.comp ![3,0,8] 1))))))).and (goodD.comp ![4,2,5] 0)

def pD : SDef ![10,9,10,10,11,9,10] (fun _ _ v =>
    ∃ x y, Pr (v 0) x y ∧ Extend
      (Edge (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) x x y) :=
  SDef.ex (τ := ![10,9,10,10,11,9,10]) 10 (SDef.ex 10 ((prD.comp ![2,1,0] 2).and
    ((edgeD.comp ![3,4,5,6,7,8,1,0] 0).or
      ((SDef.ex 10 (edgeD.comp ![4,5,6,7,8,9,2,0] 0)).not.and (SDef.eq 0 1)))))

def fD : SDef ![10,10,11,10,10,11] (fun _ _ v =>
    ∃ x y, Pr (v 0) x y ∧ Extend
      (Act (v 1) (v 2) (v 3) (v 4) (v 5)) (v 3) x y) :=
  SDef.ex (τ := ![10,10,11,10,10,11]) 10 (SDef.ex 10 ((prD.comp ![2,1,0] 2).and
    ((actD.comp ![3,4,5,6,7,1,0] 0).or
      ((SDef.ex 10 (actD.comp ![4,5,6,7,8,2,0] 0)).not.and (SDef.eq 0 5)))))
end Swap
end
end CompactCount
