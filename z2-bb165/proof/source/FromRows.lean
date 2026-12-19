import Gate42
import Z2Initial
import Z2Fixed

/- The predicates below use the *oriented* twelve rows. A name can
   denote both a point and a map. Only arguments are quotiented. -/
namespace Z165
open CountUp (I E)
open Gate42
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

abbrev L := pn 0 (I 1 0)
abbrev K (c : Nat) := pn 0 (I c c)
abbrev Q (a : Nat) := pn 0 (E a 0)
abbrev W (a c : Nat) := pn 0 (I c a)
def Rel (x y : Nat) := Generated (I x y)
theorem posE (a b : Nat) : 0 < pn a b := Nat.succ_pos _
theorem posI {a} (b) (p : 0<a) : 0 < an a b := by unfold an; have := CountUp.le_right b a; omega
theorem posJ (a) {b} (p : 0<b) : 0 < an a b := by unfold an; have := CountUp.le_left b a; omega

theorem rows (a b c n) (p : 0<c) (h : n ∈ chunk a b c) : Generated n := by
  apply Generated.row a b c n p
  unfold kept
  split
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem lawA (a b c) (p : 0<c) : Generated (rA a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
theorem lawB (a b c) (p : 0<c) : Generated (rB a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
theorem lawC (a b c) (p : 0<c) : Generated (rC a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
theorem lawD (a b c) (p : 0<c) : Generated (rD a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_self))
theorem lawF (a b c) (p : 0<c) : Generated (rF a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
theorem lawG (a b c) (p : 0<c) : Generated (rG a b c) := rows a b c _ p (List.mem_cons_self)
theorem lawH (a b c) (p : 0<c) : Generated (rH a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
theorem lawJ (a b c) (p : 0<c) : Generated (rJ a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
theorem lawK (a b c) (p : 0<c) : Generated (rK a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
theorem lawL (a b c) (p : 0<c) : Generated (rL a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
theorem lawM (a b c) (p : 0<c) : Generated (rM a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
theorem lawP (a b c) (p : 0<c) (pa : 0<a) : Generated (rP a b c) :=
  .row a b c _ p (by rw [kept,ite_eq_right (Nat.ne_of_gt pa)]; exact List.mem_cons_self)

theorem cross {c a b} (p : 0<c) (h : Rel c a) (g : Rel c b) : Rel a b :=
  Generated.det (Generated.det (lawG b a c p) h) g
theorem anchorRefl (x) : Rel x x :=
  cross (posI _ (by decide : 0 < 1)) (lawH 0 x 1 (by decide)) (lawH 0 x 1 (by decide))

theorem applyRel {a c} (p : 0<c) (h : Rel a c) (f) : Rel (an f a) (an f c) :=
  cross (posJ _ p) (Generated.det (lawC f a c p) h) (anchorRefl _)
/- The reflexive instance of the fused row gives the prefix law
   before requiring symmetry or transitivity of the whole relation. -/
theorem prfx {c} (p : 0<c) (x) : Rel (an (K c) x) (pn c x) :=
  cross (posE _ _) (Generated.det (lawP c x c p p) (anchorRefl c)) (anchorRefl _)

def raw : Z2Initial.Raw where
  eqv := Rel
  app := an
  pair := fun c x => pn (pn c c) x
  right := 1
  x := cross
  act := applyRel
  leg := Z2Initial.prefix_leg Rel an (pn (pn 1 1)) (K (pn 1 1)) cross applyRel
    (posE (pn 1 1)) (fun a => posI a (posE _ _)) (fun a => prfx (by decide) a)
  project a := lawH 0 a 1 (by decide)
  pp := posE (pn 1 1)
  pa a := posI _ (by decide : 0 < 1)

theorem eSym {a b} (h : Rel a b) : Rel b a := raw.symm h
theorem eTrans {a b c} (h : Rel a b) (g : Rel b c) : Rel a c := raw.trans h g
theorem both {a b x y} (pa : 0<a) (pb : 0<b) (e : Rel a b) (h : Rel x y) :
    Rel (pn a x) (pn b y) :=
  eTrans (eSym (prfx pa x)) (eTrans (eSym (Generated.det (lawP b x a pa pb) e))
    (eTrans (eSym (prfx pb x)) (eTrans (raw.action h (K b)) (prfx pb y))))

def relSet : Setoid Nat := ⟨Rel,raw.equivalence⟩
abbrev V := Quotient relSet
def v (n : Nat) : V := Quotient.mk relSet n
theorem ve {a b} (h : Rel a b) : v a = v b := Quotient.sound h
theorem existsPos (x : V) : ∃ a, 0<a ∧ v a = x := by
  induction x using Quotient.ind with
  | _ a => exact ⟨raw.name a,raw.pa a,ve (raw.project a)⟩
def ev (a : Nat) : V → V := Quotient.lift (fun b => v (an a b)) (fun _ _ e => ve (raw.action e a))
def pair : V → V → V := Quotient.lift₂ (fun a b => v (pn (raw.name a) b))
  (fun _ _ _ _ e h => ve (both (raw.pa _) (raw.pa _) (raw.lift e) h))
@[simp] theorem act (a b) : ev a (v b) = v (an a b) := rfl
theorem pv {a} (pa : 0<a) (b) : pair (v a) (v b) = v (pn a b) :=
  ve (both (raw.pa a) pa (raw.project a) (raw.refl b))

theorem left (x y) : ev L (pair x y) = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  rw [pv p,act]
  exact (ve (lawD b 0 a p)).symm
theorem comp (a b x) : ev (an a b) x = ev a (ev b x) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  exact (ve (lawK b a c p)).symm
theorem fork {a} (p : 0<a) (b x) : ev (pn a b) x = pair (ev a x) (ev b x) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  rw [act,act,act,pv (posI c p)]
  exact (ve (lawF b c a p)).symm
theorem prefixMap {a} (p : 0<a) (x) : ev (K a) x = pair (v a) x := by
  obtain ⟨b,_,rfl⟩ := existsPos x
  rw [pv p]
  exact ve (prfx p b)
/- A name for a constant map exists by the prefix and projection rows. -/
theorem constantMap (x : V) : ∃ a : Nat, 0<a ∧ ∀ t, ev a t = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  exact ⟨an L (K a),posI _ (posE _ _),fun t => by rw [comp,prefixMap p,left]⟩

theorem fixed0 : ev 0 (v 0) = v 0 := rfl
theorem idem (x : V) : ev 0 (ev 0 x) = ev 0 x := (comp 0 0 x).symm
def D (x y t : V) := ev 1 (pair (pair x y) t)
theorem diagonal (x t : V) : D x x t = t := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨a,_,rfl⟩ := existsPos t
  rw [D,pv p,pv (posE _ _),act]
  exact ve (lawH 0 a c p)
/- Use the diagonal gate as the right projection. The left projection
   must now run twice. A named identity comes from the same diagonal. -/
abbrev ident := an 1 (K (pn 1 1))
theorem posIdent : 0 < ident := posI _ (by decide : 0 < 1)
theorem ident_ok (x) : ev ident x = x := by
  rw [ident,comp,prefixMap (posE 1 1),← pv (by decide : 0<1)]
  exact diagonal _ _
abbrev LL := an L L
theorem getL (x y) : ev LL (pair (pair x x) y) = x := by rw [LL,comp,left,left]
abbrev dupName := pn ident ident
theorem dup_ok (x) : ev dupName x = pair x x := by rw [dupName,fork posIdent,ident_ok]
theorem collapse (x y : V) (f) : D x y (ev f x) = D x y (ev f y) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  simp only [D,pv p,act,pv (posE _ _)]
  exact ve (lawB f b c p)

theorem distr (x y) : ev 0 (pair x y) = pair (ev 0 x) (ev 0 y) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  rw [pv p,act,act,act,pv (posJ 0 p)]
  exact ve (lawA 0 b c p)
theorem codes {a} (pa : 0<a) (x : V) : ev 1 (pair (v (Q a)) (ev 0 x)) = ev a (ev 0 x) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  rw [act,pv (posE _ _),act,act]
  exact ve (lawL 0 c a pa)
theorem pick (a x) : ∃ y, ev (Q a) x = ev 0 (ev a (pair x y)) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  refine ⟨v (W a c), ?_⟩
  rw [pv p]
  exact (ve (lawJ a 0 c p)).symm
theorem rawCheck (a x y) : D (ev (Q a) x) (v 0) (ev a (pair x y)) = v 0 := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  change ev 1 (pair (pair (ev (Q a) (v c)) (v 0)) (ev a (pair (v c) (v b)))) = v 0
  rw [act,pv (posI _ (posE _ _)),pv p,act,pv (posE _ _),act]
  exact ve (lawM a b c p)
/- Apply the quantifier to the constant function with value x. -/
theorem erase (x : V) : D (ev 0 x) (v 0) x = v 0 := by
  obtain ⟨a,_,e⟩ := constantMap x
  obtain ⟨y,s⟩ := pick a (v 0)
  have r := rawCheck a (v 0) y
  rwa [s,e] at r

theorem erase0 (x : V) : D (ev 0 x) (v 0) (v 0) = v 0 := by
  have r := collapse (ev 0 x) (v 0) 0
  rw [idem,fixed0] at r
  exact r.symm.trans (by simpa only [idem] using erase (ev 0 x))

/- Correct the raw gate by its value at zero. The corrected gate is
   represented using only composition, pairing and constant maps. -/
noncomputable section
def rep (g : V → V) := ∃ a : Nat, 0<a ∧ ∀ t, ev a t = g t
theorem rep.post {g} (e : rep g) (a) : rep (fun t => ev a (g t)) := by
  obtain ⟨b,p,k⟩ := e
  exact ⟨an a b,posJ _ p,fun t => by rw [comp,k]⟩
theorem rep.pairing {f g} (e : rep f) (h : rep g) : rep (fun t => pair (f t) (g t)) := by
  obtain ⟨a,p,k⟩ := e
  obtain ⟨b,_,d⟩ := h
  exact ⟨pn a b,posE _ _,fun t => by rw [fork p,k,d]⟩
theorem corrected : rep (fun t =>
    D (ev 0 (ev 1 (pair (ev L t) (v 0)))) (v 0) (ev 1 t)) := by
  have l : rep (ev L) := ⟨L,posE _ _,fun _ => rfl⟩
  have z : rep (fun _ => v 0) := constantMap _
  have d : rep (ev 1) := ⟨1,by decide,fun _ => rfl⟩
  exact ((((((l.pairing z).post 1).post 0).pairing z).pairing d).post 1)
def delta : Nat := corrected.choose
theorem delta_eq (x y t) : ev delta (pair (pair x y) t) =
    D (ev 0 (D x y (v 0))) (v 0) (D x y t) := by
  unfold delta
  rw [corrected.choose_spec.2]
  dsimp only
  rw [left]
  rfl

def data : Z2Fixed.Data V Nat where
  ev := ev
  pair := pair
  l := L
  r := 1
  d := delta
  z := v 0
  w := v 1
  left := left
  right := diagonal
  pos := fun i => 0<i
  posL := posE _ _
  posR := by decide
  constMap := constantMap
  compose f g p := ⟨an f g,posJ _ p,comp f g⟩
  fork f g p := ⟨pn f g,posE _ _,fork p g⟩
  pass := by
    intro x t
    rw [delta_eq,diagonal,fixed0,diagonal,diagonal]
  coequal := by
    intro x y f
    rw [delta_eq,delta_eq,collapse x y f]
  null := fun x y => (delta_eq x y (v 0)).trans (erase _)

theorem checkQ (a x y) : data.gate (ev (Q a) x) (v 0) (ev a (pair x y)) = v 0 := by
  change ev delta (pair (pair (ev (Q a) x) (v 0)) (ev a (pair x y))) = v 0
  rw [delta_eq,rawCheck,erase0]

/- The fixed nonzero marker in the arithmetic universe is H(1).
   Any congruence identifying it with zero would identify 1 with zero. -/
theorem mark {T} (h : data.Cong T) (p : data.Separates T) : ¬T (ev 0 (v 1)) (v 0) := by
  intro e
  have a : T (D (ev 0 (v 1)) (v 0) (v 1)) (D (v 0) (v 0) (v 1)) :=
    h.act 1 (h.pairing (h.pairing e (h.refl (v 0))) (h.refl (v 1)))
  rw [erase,diagonal] at a
  exact p (h.symm a)

theorem different (n : ¬ Generated 2) : data.w ≠ data.z :=
  fun h => n (show Rel 0 1 from Quotient.exact (show v 0 = v 1 from h.symm))
def enum (i : Nat) := (v (CountUp.unpair i).1,v (CountUp.unpair i).2)
theorem onto (x y : V) : ∃ i, enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩
#print axioms data
end
end Z165
