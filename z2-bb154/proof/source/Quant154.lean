import Read154
import Realize154

namespace Second.Pres
open Ctx
noncomputable section
namespace Pt
variable {m : Pres} {f : Pt m → Pt m}

/- Minimize the output shape, never the set-valued witness. -/
def occurs (f : Pt m → Pt m) (x : Pt m) (i : m.N) :=
 i ≠ m.z ∧ ∃ y, (f (pair x y)).tag=i
def first (f : Pt m → Pt m) (x : Pt m) (i : m.N) :=
 occurs f x i ∧ ∀ j, m.Lt j i → ¬occurs f x j
def Pick (f : Pt m → Pt m) (x y : Pt m) :=
 y=H y ∧ first f x y.tag
theorem occurs_def (g : Good f) {c : Ctx m} {x i} (a : Reg c x) (b : Num c i) :
    Def c (fun v => occurs f (x v) (i v)) := by
 apply Def.and (b.eq (fixed _ _)).neg
 apply exP
 exact (g (a.more.pair (here _))).tag.eq b.more
theorem pick_def (g : Good f) : Visible (Pick f) := by
 intro c x y a b
 apply Def.and (b.eq b.tag.pure)
 apply Def.and (occurs_def g a b.tag)
 apply allN
 exact ((fresh _).lt b.tag.up).imp (occurs_def g a.up (fresh _)).neg
theorem pick_one : Unique (Pick f) := by
 intro x y z u v
 have e : y.tag=z.tag := by
   rcases m.compareLe y.tag z.tag with h|h
   · exact (m.splitLe h).resolve_right (fun k => v.2.2 _ k u.2.1)
   · exact (u.2.2 _ h v.2.1).elim
 exact u.1.trans ((congrArg (pure m) e).trans v.1.symm)

theorem hit (g : Good f) (x : Pt m) (a : ∃ i, occurs f x i) :
    ∃ i, run (Pick f) x = pure m i ∧ occurs f x i := by
 obtain ⟨i,o,h⟩ := m.minN (p:=occurs f x) (occurs_def g (pt _ x) (fresh _)) a
 exact ⟨i,pick_one.hit (y:=pure m i) ⟨rfl,o,h⟩,o⟩
theorem vanishes (g : Good f) (x y : Pt m) (e : run (Pick f) x = zero m) :
    f (pair x y) = zero m := by
 apply tag0
 apply Classical.byContradiction
 intro h
 obtain ⟨i,k,u,_⟩ := hit g x ⟨_,h,y,rfl⟩
 exact u (congrArg tag (k.symm.trans e))
theorem witness (g : Good f) (x : Pt m) : ∃ y, run (Pick f) x = H (f (pair x y)) := by
 by_cases a : ∃ i, occurs f x i
 · obtain ⟨i,h,_,y,rfl⟩ := hit g x a
   exact ⟨y,h⟩
 · have e : run (Pick f) x = zero m := miss (fun ⟨_,v⟩ => a ⟨_,v.2.1⟩)
   refine ⟨x,?_⟩
   rw [vanishes g x x e,e];rfl
end Pt

open Pt
def realize (m : Pres) : Z154.Realization where
 D := Pt m
 G := Good
 z := zero m
 w := one m
 ne := fun h => m.ok.ne _ (congrArg tag h.symm)
 H := H
 U := U
 P := pair
 hz := rfl
 uz := by
   apply miss
   rintro ⟨y,(⟨a,h⟩|⟨k,i,_,h,_⟩)|⟨t,h⟩⟩
   · exact m.ok.ne _ (congrArg tag h.symm)
   · exact m.ok.ne _ (congrArg tag h.symm)
   · exact m.ok.ne _ (congrArg tag h.symm)
 left := project
 diag := diag
 kill := kill
 goodH := fun a => a.tag.pure
 goodU := dispatch_one.good dispatch_def
 comp := fun {_ _} a b {_ _} k => a (b k)
 fork := fun {_ _} a b {_ _} k => (a k).pair (b k)
 pre := fun x {_ _} k => (pt _ x).pair k
 code := by
   intro f g
   obtain ⟨k,e⟩ := code (m:=m) (f:=fun x => f (run Left x)) (fun a => g (lg a))
   refine ⟨k,fun x y => ?_⟩
   rw [e,hp,lone.hit (show Left (pair (H x) (H y)) (H x) from ⟨_,rfl⟩)]
 quant := fun {f} g => ⟨run (Pick f),pick_one.good (pick_def g),witness g,vanishes g⟩

theorem no_two (m : Pres) : ¬Gate42.Generated 2 := m.realize.no_two
#print axioms no_two
end
end Second.Pres
