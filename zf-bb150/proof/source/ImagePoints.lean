import RawImage
namespace ImagePoints
open Gate42
open RawImage
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Pos := {n : Nat // 0 < n}
def posSet : Setoid Pos where
  r x y := Rel x.val y.val
  iseqv := ⟨fun x => refl x.property,fun {x _y} h => sym x.property h,
    fun {_x y z} h g => RawImage.trans y.property z.property h g⟩
abbrev V := Quotient posSet
def name (n : Nat) : Pos := if h : 0<n then ⟨n,h⟩ else ⟨z,zpos⟩
def v (n : Nat) : V := Quotient.mk posSet (name n)
theorem name_eq {a} (p : 0<a) : name a = ⟨a,p⟩ := dite_eq_left p
theorem ve {a b} (p : 0<a) (q : 0<b) (e : Rel a b) : v a = v b := by
  rw [v,v,name_eq p,name_eq q]
  exact Quotient.sound e
theorem existsPos (x : V) : ∃ a, 0<a ∧ v a = x := by
  induction x using Quotient.ind with
  | _ a => exact ⟨a.val,a.property,by rw [v,name_eq a.property]⟩
def ev (f : Nat) : V → V := Quotient.lift (fun x : Pos => v (an f x.val))
  (fun x y e => ve (posJ f x.property) (posJ f y.property)
    (RawImage.act y.property e f))
theorem applyAt (f : Nat) {a} (p : 0<a) : ev f (v a) = v (an f a) := by
  rw [v,name_eq p]; rfl
theorem both {a b x y} (pa : 0<a) (pb : 0<b) (e : Rel a b) (h : Rel x y)
    (py : 0<y) : Rel (pn a x) (pn b y) := by
  have k := posI x (show 0 < K a from posE _ _)
  have f : Rel (an (K a) x) (pn b x) := Generated.det (lawP a x b pb pa) (sym pa e)
  exact trans (posE _ _) (posE _ _)
    (trans k (posE _ _) (sym k (RawImage.prefixMap pa x)) f) (second py pb h)
def pair : V → V → V := Quotient.lift₂ (fun a b : Pos => v (pn a.val b.val))
  (fun a _b c d e h => ve (posE _ _) (posE _ _) (both a.property c.property e h d.property))
theorem pv {a b} (p : 0<a) (q : 0<b) : pair (v a) (v b) = v (pn a b) := by
  rw [v,v,name_eq p,name_eq q]; rfl
theorem mzero {x} (p : 0<x) (h : Rel 0 x) : v x = v 0 := by
  rw [v,name_eq p]; exact Quotient.sound (normalize p h)
theorem comp (a) {b} (p : 0<b) (x) : ev (an a b) x = ev a (ev b x) := by
  obtain ⟨c,q,rfl⟩ := existsPos x
  rw [applyAt _ q,applyAt _ q,applyAt _ (posJ _ q)]
  exact (ve (posJ _ (posJ _ q)) (posJ _ q) (lawK a c b p)).symm
theorem fork {a} (p : 0<a) (b x) : ev (pn a b) x = pair (ev a x) (ev b x) := by
  obtain ⟨c,q,rfl⟩ := existsPos x
  rw [applyAt _ q,applyAt _ q,applyAt _ q,pv (posJ _ q) (posJ _ q)]
  exact (ve (posE _ _) (posJ _ q) (lawF b c a p)).symm
theorem prefixMap {a} (p : 0<a) (x) : ev (K a) x = pair (v a) x := by
  obtain ⟨b,q,rfl⟩ := existsPos x
  rw [pv p q,applyAt _ q]
  exact ve (posJ _ q) (posE _ _) (RawImage.prefixMap p b)

def T (x y : V) := ev 0 (pair x y)
def D (x y t : V) := T (pair x t) y
theorem pv0 {a} (p : 0<a) : pair (v a) (v 0) = v (pn a 0) := by
  have one : 0<1 := by decide
  have h : Rel 0 z := pass one (refl one) 0
  rw [← mzero zpos h,pv p zpos]
  exact (ve (posE _ _) (posE _ _) (second zpos p h)).symm


theorem diagonal (x t : V) : D x x t = t := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨a,q,rfl⟩ := existsPos t
  rw [D,T,pv p q,pv (posE _ _) p,applyAt _ (posE _ _)]
  exact (ve q (posJ _ (posE _ _)) (pass p (refl p) a)).symm

abbrev L := 1
theorem posL : 0 < L := by decide
theorem left (x y : V) : ev L (pair x y) = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  obtain ⟨b,q,rfl⟩ := existsPos y
  rw [pv p q,applyAt _ (posE _ _)]
  exact ve (posJ _ (posE _ _)) p (lawD 0 b a p)

theorem constantMap (x : V) : ∃ a : Nat, 0<a ∧ ∀ t, ev a t = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  exact ⟨an L (K a),posI _ posL,fun t => by rw [comp L (show 0 < K a from posE _ _),prefixMap p,left]⟩

theorem collapse (x y : V) (f) : D x y (ev f x) = D x y (ev f y) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,q,rfl⟩ := existsPos y
  unfold D T
  rw [applyAt _ p,applyAt _ q,pv p (posJ _ p),pv p (posJ _ q),
      pv (posE _ _) q,pv (posE _ _) q,applyAt _ (posE _ _),applyAt _ (posE _ _)]
  exact (ve (posJ _ (posE _ _)) (posJ _ (posE _ _)) (lawB f b c p)).symm

theorem action (a b) : v (an a b) = ev a (v b) := by
  by_cases h : 0 < b
  · exact (applyAt a h).symm
  have u : b = 0 := by omega
  subst b
  have e : Rel 0 z := pass (by decide : 0<1) (refl (by decide : 0<1)) 0
  have t := act zpos e a
  rw [← mzero zpos e, applyAt _ zpos]
  by_cases p : 0 < an a 0
  · exact ve p (posJ _ zpos) t
  rw [show an a 0 = 0 by omega] at t ⊢
  exact (mzero (posJ _ zpos) t).symm

theorem pairing {a} (p : 0<a) (b) : v (pn a b) = pair (v a) (v b) := by
  by_cases q : 0<b
  · exact (pv p q).symm
  rw [show b=0 by omega, pv0 p]

theorem inverse {c} (p : 0<c) (x : V) :
    ev c (ev (H c) (ev c x)) = ev c x := by
  obtain ⟨b,q,rfl⟩ := existsPos x
  have g := ve (posJ (an c (H c)) (posJ c q)) (posJ c q) (lawM 0 b c p)
  rw [action, action c b, comp c (show 0 < H c from posI _ p)] at g
  exact g

def code (c a : Nat) := T (v (Q (H c))) (v (Q a))
theorem fusion {c} (p : 0<c) (a : Nat) (x : V) :
    T (v (Q c)) (pair (code c a) x) =
    T (ev c (T (v (Q c)) x)) (ev a (T (v (Q c)) x)) := by
  obtain ⟨b,q,rfl⟩ := existsPos x
  let u := an 0 (pn (Q c) b)
  let s := an 0 (pn (Q (H c)) (Q a))
  let g := an 0 (pn c a)
  have hu : 0 < u := posJ 0 (posE _ _)
  have hs : 0 < s := posJ 0 (posE _ _)
  have e : v (an g u) = v (an 0 (pn (Q c) (pn s b))) :=
    ve (posJ g hu) (posJ 0 (posE _ _)) (lawFusion a b c p)
  have veq : v u = T (v (Q c)) (v b) := by
    unfold u T
    rw [action,pairing (show 0 < Q c from posE _ _)]
  have seq : v s = code c a := by
    unfold s code T
    rw [action,pairing (show 0 < Q (H c) from posE _ _)]
  rw [action g u,veq,action 0 (pn (Q c) (pn s b)),pairing (show 0 < Q c from posE _ _),pairing hs,seq] at e
  unfold g at e
  rw [comp 0 (show 0 < pn c a from posE _ _),fork p] at e
  exact e.symm

theorem nontrivial (n : ¬ Generated 2) : v 0 ≠ v 1 := by
  intro e
  exact separated n (Quotient.exact e)

#print axioms fusion
#print axioms inverse
end ImagePoints
