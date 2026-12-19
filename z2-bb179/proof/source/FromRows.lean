import Gate42
import Z2Initial
import Z2Fixed

/- The predicates below use the *oriented* sixteen rows. A name can
   denote both a point and a map. Only arguments are quotiented. -/
namespace Z179
open CountUp (I E)
open Gate42
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

abbrev L := E 0 (I 0 1)
abbrev R := E 0 (I 1 1)
abbrev K (c : Nat) := E 0 (I c 0)
abbrev Q (a : Nat) := E 0 (E a 0)
abbrev W (a c : Nat) := E 0 (I a c)
def Rel (x y : Nat) := Generated (I x y)
theorem posE (a b : Nat) : 0 < E a b := Nat.succ_pos _
theorem posI {a} (b) (p : 0<a) : 0 < I a b := by have := CountUp.le_left a b; omega
theorem posJ (a) {b} (p : 0<b) : 0 < I a b := by have := CountUp.le_right a b; omega

theorem rows (a b c n) (p : 0<c) (h : n ∈ chunk a b c) : Generated n := by
  apply Generated.row a b c n p
  unfold kept
  split
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem lawA (a b c) (p : 0<c) : Generated (rA a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))))
theorem lawB (a b c) (p : 0<c) : Generated (rB a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))
theorem lawC (a b c) (p : 0<c) : Generated (rC a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))
theorem lawD (a b c) (p : 0<c) : Generated (rD a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
theorem lawE (a b c) (p : 0<c) : Generated (rE a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
theorem lawF (a b c) (p : 0<c) : Generated (rF a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
theorem lawG (a b c) (p : 0<c) : Generated (rG a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
theorem lawH (a b c) (p : 0<c) : Generated (rH a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
theorem lawI (a b c) (p : 0<c) : Generated (rI a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
theorem lawJ (a b c) (p : 0<c) : Generated (rJ a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
theorem lawK (a b c) (p : 0<c) : Generated (rK a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem lawL (a b c) (p : 0<c) : Generated (rL a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
theorem lawM (a b c) (p : 0<c) : Generated (rM a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
theorem lawN (a b c) (p : 0<c) : Generated (rN a b c) := rows a b c _ p (List.mem_cons_of_mem _ List.mem_cons_self)
theorem lawO (a b c) (p : 0<c) : Generated (rO a b c) := rows a b c _ p List.mem_cons_self
theorem lawP (a b c) (p : 0<c) (pa : 0<a) : Generated (rP a b c) :=
  .row a b c _ p (by rw [kept,ite_eq_right (Nat.ne_of_gt pa)]; exact List.mem_cons_self)

theorem cross {c a b} (p : 0<c) (h : Rel c a) (g : Rel c b) : Rel a b :=
  Generated.det (Generated.det (lawG a b c p) h) g
theorem applyRel {a c} (p : 0<c) (h : Rel a c) (f) : Rel (I f a) (I f c) :=
  Generated.det (lawC f a c p) h
def raw : Z2Initial.Raw where
  eqv := Rel
  app := I
  pair := E
  right := R
  x := cross
  act := applyRel
  leg := Z2Initial.prefix_leg Rel I (E 1) (K 1) cross applyRel
    (posE 1) (fun a => posI a (posE _ _)) (fun a => lawI 0 a 1 (by decide))
  project a := lawO 0 a 1 (by decide)
  pp := posE 1
  pa a := posI _ (posE _ _)

theorem eSym {a b} (h : Rel a b) : Rel b a := raw.symm h
theorem eTrans {a b c} (h : Rel a b) (g : Rel b c) : Rel a c := raw.trans h g
theorem prfx {c} (p : 0<c) (x) : Rel (I (K c) x) (E c x) := lawI 0 x c p
theorem both {a b x y} (pa : 0<a) (pb : 0<b) (e : Rel a b) (h : Rel x y) :
    Rel (E a x) (E b y) :=
  eTrans (Generated.det (lawP b x a pa pb) e)
    (eTrans (eSym (prfx pb x)) (eTrans (raw.action h (K b)) (prfx pb y)))

def relSet : Setoid Nat := ⟨Rel,raw.equivalence⟩
abbrev V := Quotient relSet
def v (n : Nat) : V := Quotient.mk relSet n
theorem ve {a b} (h : Rel a b) : v a = v b := Quotient.sound h
theorem existsPos (x : V) : ∃ a, 0<a ∧ v a = x := by
  induction x using Quotient.ind with
  | _ a => exact ⟨raw.name a,raw.pa a,ve (raw.project a)⟩
def ev (a : Nat) : V → V := Quotient.lift (fun b => v (I a b)) (fun _ _ e => ve (raw.action e a))
def pair : V → V → V := Quotient.lift₂ (fun a b => v (E (raw.name a) b))
  (fun _ _ _ _ e h => ve (both (raw.pa _) (raw.pa _) (raw.lift e) h))
@[simp] theorem act (a b) : ev a (v b) = v (I a b) := rfl
theorem pv {a} (pa : 0<a) (b) : pair (v a) (v b) = v (E a b) :=
  ve (both (raw.pa a) pa (raw.project a) (raw.refl b))

theorem left (x y) : ev L (pair x y) = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  rw [pv p,act]
  exact (ve (lawD 0 b a p)).symm
theorem right (x y) : ev R (pair x y) = y := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  rw [pv p,act]
  exact ve (lawO 0 b a p)
theorem comp (a b x) : ev (I a b) x = ev a (ev b x) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  exact (ve (lawK a b c p)).symm
theorem fork {a} (p : 0<a) (b x) : ev (E a b) x = pair (ev a x) (ev b x) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  rw [act,act,act,pv (posI c p)]
  exact ve (lawF b c a p)
theorem prefixMap {a} (p : 0<a) (x) : ev (K a) x = pair (v a) x := by
  obtain ⟨b,_,rfl⟩ := existsPos x
  rw [pv p]
  exact ve (prfx p b)
def data : Z2Fixed.Data V Nat where
  ev := ev
  pair := pair
  l := L
  r := R
  d := 1
  z := v 0
  w := v 1
  left := left
  right := right
  pos := fun i => 0<i
  posL := posE _ _
  posR := posE _ _
  constMap := by
    intro x
    obtain ⟨a,p,rfl⟩ := existsPos x
    exact ⟨I L (K a),posI _ (posE _ _),fun t => by rw [comp,prefixMap p,left]⟩
  compose f g p := ⟨I f g,posJ _ p,comp f g⟩
  fork f g p := ⟨E f g,posE _ _,fork p g⟩
  pass := by
    intro x t
    obtain ⟨c,p,rfl⟩ := existsPos x
    obtain ⟨a,_,rfl⟩ := existsPos t
    rw [pv p,pv (posE _ _),act]
    exact (ve (lawH a 0 c p)).symm
  coequal := by
    intro x y f
    obtain ⟨c,p,rfl⟩ := existsPos x
    obtain ⟨b,_,rfl⟩ := existsPos y
    simp only [pv p,act,pv (posE _ _)]
    exact (ve (lawB f b c p)).symm
  null := by
    intro x y
    obtain ⟨c,p,rfl⟩ := existsPos x
    obtain ⟨b,_,rfl⟩ := existsPos y
    rw [pv p,pv (posE _ _),act]
    exact (ve (lawN 0 b c p)).symm

theorem fixed0 : ev 0 (v 0) = v 0 := rfl
theorem fixed1 : ev 0 (v 1) = v 1 := (ve (lawE 0 0 1 (by decide))).symm
theorem distr (x y) : ev 0 (pair x y) = pair (ev 0 x) (ev 0 y) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  rw [pv p,act,act,act,pv (posJ 0 p)]
  exact ve (lawA 0 b c p)
theorem codes (a x) : ev 1 (pair (v (Q a)) (ev 0 x)) = ev a (ev 0 x) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  rw [act,pv (posE _ _),act,act]
  exact (ve (lawL a 0 c p)).symm
theorem pick (a x) : ∃ y, ev (Q a) x = ev 0 (ev a (pair x y)) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  refine ⟨v (W a c), ?_⟩
  rw [pv p]
  exact ve (lawJ a 0 c p)
theorem checkQ (a x y) : data.gate (ev (Q a) x) (v 0) (ev a (pair x y)) = v 0 := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  change ev 1 (pair (pair (ev (Q a) (v c)) (v 0)) (ev a (pair (v c) (v b)))) = v 0
  rw [act,pv (posI _ (posE _ _)),pv p,act,pv (posE _ _),act]
  exact (ve (lawM a b c p)).symm
theorem different (n : ¬ Generated 2) : data.w ≠ data.z :=
  fun h => n (show Rel 0 1 from Quotient.exact (show v 0 = v 1 from h.symm))
def enum (i : Nat) := (v (CountUp.unpair i).1,v (CountUp.unpair i).2)
theorem onto (x y : V) : ∃ i, enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩
#print axioms data
end Z179
