import Gate42
import Z2Initial
import Z2Fixed

/- The predicates below use the *oriented* ten rows. A name can
   denote both a point and a map. Only arguments are quotiented. -/
namespace Z160
open CountUp (I E)
open Gate42
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

abbrev L := pn 0 1
abbrev K (c : Nat) := an c 0
abbrev Q (a : Nat) := pn 0 (a+2)
abbrev R (a : Nat) := pn 0 (I 0 a)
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
theorem lawB (a b c) (p : 0<c) : Generated (rB a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
theorem lawD (a b c) (p : 0<c) : Generated (rD a b c) := rows a b c _ p (List.mem_cons_self)
theorem lawF (a b c) (p : 0<c) : Generated (rF a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
theorem lawG (a b c) (p : 0<c) : Generated (rG a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
theorem lawH (a b c) (p : 0<c) : Generated (rH a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
theorem lawJ (a b c) (p : 0<c) : Generated (rJ a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
theorem lawK (a b c) (p : 0<c) : Generated (rK a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_self))
theorem lawL (a b c) (p : 0<c) : Generated (rL a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
theorem lawM (a b c) (p : 0<c) : Generated (rM a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
theorem lawP (a b c) (p : 0<c) (pa : 0<a) : Generated (rP a b c) :=
  .row a b c _ p (by rw [kept,ite_eq_right (Nat.ne_of_gt pa)]; exact List.mem_cons_self)

theorem cross {c a b} (p : 0<c) (h : Rel c a) (g : Rel c b) : Rel a b :=
  Generated.det (Generated.det (lawG b a c p) h) g

/-- The guarded gate passes any value when its inputs have been identified. -/
theorem passRel {b c} (p : 0<c) (h : Rel b c) (x) :
    Rel (an 0 (pn (pn c b) x)) x :=
  Generated.det (lawH x b c p) h

/-- D supplies a strictly positive target. -/
theorem anchorRefl (x) : Rel x x := by
  have seed := cross (by decide : 0<1) (lawD 0 1 1 (by decide)) (lawD 0 1 1 (by decide))
  have leg := passRel (posI _ (posE _ _)) seed x
  exact cross (posJ 0 (posE _ _)) leg leg

/-- Application congruence follows by applying the same gate to both
    values and using row B. Both intermediate anchors are positive. -/
theorem applyRel {a c} (p : 0<c) (h : Rel a c) (f) : Rel (an f a) (an f c) := by
  have xa := passRel p h (an f a)
  have xc := passRel p h (an f c)
  have e := lawB f a c p
  have pos (x : Nat) := posJ 0 (posE (pn c a) x)
  exact cross (pos _) (cross (pos _) e xa) xc
/- The reflexive instance of the fused row gives the prefix law
   before requiring symmetry or transitivity of the whole relation. -/
theorem prfx {c} (p : 0<c) (x) : Rel (an (K c) x) (pn c x) :=
  cross (posE _ _) (Generated.det (lawP c x c p p) (anchorRefl c)) (anchorRefl _)

def raw : Z2Initial.Raw where
  eqv := Rel
  app := an
  pair := fun c x => pn (pn c c) x
  right := 0
  x := cross
  act := applyRel
  leg := Z2Initial.prefix_leg Rel an (pn (pn 1 1)) (K (pn 1 1)) cross applyRel
    (posE (pn 1 1)) (fun a => posI a (posI _ (posE _ _))) (fun a => prfx (by decide) a)
  project a := passRel (by decide : 0 < 1) (anchorRefl 1) a
  pp := posE (pn 1 1)
  pa a := posJ 0 (posE _ _)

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
theorem comp (a) {b} (p : 0<b) (x) : ev (an a b) x = ev a (ev b x) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  exact ve (lawK a c b p)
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
  exact ⟨an L (K a),posI _ (posE _ _),fun t => by rw [comp L (posI 0 p),prefixMap p,left]⟩

theorem fixed0 : ev 0 (v 0) = v 0 := rfl
abbrev hz := ev 1 (v 0)
def D (x y t : V) := ev 0 (pair (pair x y) t)
theorem diagonal (x t : V) : D x x t = t := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨a,_,rfl⟩ := existsPos t
  rw [D,pv p,pv (posE _ _),act]
  exact ve (passRel p (anchorRefl c) a)
/- Use the diagonal gate as the right projection. The left projection
   must now run twice. A named identity comes from the same diagonal. -/
abbrev ident := an 0 (K (pn 1 1))
theorem posIdent : 0 < ident := posJ 0 (posI 0 (posE _ _))
theorem ident_ok (x) : ev ident x = x := by
  rw [ident,comp 0 (posI 0 (posE 1 1)),prefixMap (posE 1 1),← pv (by decide : 0<1)]
  exact diagonal _ _
abbrev LL := an L L
theorem getL (x y) : ev LL (pair (pair x x) y) = x := by rw [LL,comp L (posE _ _),left,left]
abbrev dupName := pn ident ident
theorem dup_ok (x) : ev dupName x = pair x x := by rw [dupName,fork posIdent,ident_ok]
theorem collapse (x y : V) (f) : D x y (ev f x) = D x y (ev f y) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  simp only [D,pv p,act,pv (posE _ _)]
  exact (ve (lawB f b c p)).symm

/-- There is a name for the identity map with any prescribed point.
    This lets us assign a point in the range of a map to its own name. -/
theorem chooseId (d : V) : ∃ i : Nat, 0<i ∧ v i = d ∧ ∀ x, ev i x = x := by
  let a := v 0
  let t := pair (pair a a) d
  obtain ⟨j,p,e⟩ := constantMap t
  let k := an j ident
  have pk : 0<k := posI _ p
  have pt : v k = t := e (v ident)
  have ek (y) : ev k y = t := by rw [show k = an j ident from rfl,comp j posIdent,e]
  let u := an L (K k)
  have pu : 0<u := posI _ (posE _ _)
  have up : v u = pair a a := by
    change ev L (ev k (v 0)) = _
    rw [ek]
    exact left _ _
  have eu (y) : ev u y = t := by
    rw [show u = an L (K k) from rfl,comp L (posI _ pk),prefixMap pk,left,pt]
  refine ⟨an 0 (K u),posJ 0 (posI _ pu),?_,?_⟩
  · change ev 0 (ev u (v 0)) = d
    rw [eu]
    exact diagonal _ _
  · intro x
    rw [comp 0 (posI _ pu),prefixMap pu,up]
    exact diagonal _ _

theorem codes {a : Nat} (p : 0<a) (x : V) :
    ev 0 (pair (v (R a)) (ev 1 (pair (v a) x))) = ev a (ev 1 x) := by
  obtain ⟨b,_,rfl⟩ := existsPos x
  rw [pv p,act,pv (posE _ _),act,act,act]
  exact (ve (lawL 0 b a p)).symm
theorem pick (a x) : ∃ y, ev (Q a) x = ev 1 (ev a (pair x y)) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  refine ⟨v (W a c), ?_⟩
  rw [pv p]
  exact (ve (lawJ a 0 c p)).symm
theorem rawCheck (a x y) : D (ev (Q a) x) hz (ev a (pair x y)) = v 0 := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  change ev 0 (pair (pair (ev (Q a) (v c)) (v (an 1 0))) (ev a (pair (v c) (v b)))) = v 0
  rw [act,pv (posI _ (posE _ _)),pv p,act,pv (posE _ _),act]
  exact ve (lawM a b c p)
/- Apply the quantifier to the constant function with value x. -/
theorem erase (x : V) : D (ev 1 x) hz x = v 0 := by
  obtain ⟨a,_,e⟩ := constantMap x
  obtain ⟨y,s⟩ := pick a (v 0)
  have r := rawCheck a (v 0) y
  rwa [s,e] at r

/- Correct the raw gate by its value at zero. The corrected gate is
   represented using only composition, pairing and constant maps. -/
noncomputable section
def rep (g : V → V) := ∃ a : Nat, 0<a ∧ ∀ t, ev a t = g t
theorem rep.post {g} (e : rep g) (a) : rep (fun t => ev a (g t)) := by
  obtain ⟨b,p,k⟩ := e
  exact ⟨an a b,posJ _ p,fun t => by rw [comp a p,k]⟩
theorem rep.pairing {f g} (e : rep f) (h : rep g) : rep (fun t => pair (f t) (g t)) := by
  obtain ⟨a,p,k⟩ := e
  obtain ⟨b,_,d⟩ := h
  exact ⟨pn a b,posE _ _,fun t => by rw [fork p,k,d]⟩
theorem corrected : rep (fun t =>
    D (ev 1 (ev 0 (pair (ev L t) (v 0)))) hz (ev 0 t)) := by
  have l : rep (ev L) := ⟨L,posE _ _,fun _ => rfl⟩
  have z : rep (fun _ => v 0) := constantMap _
  have d : rep (ev 0) := ⟨an 0 ident,posJ 0 posIdent,fun x => by rw [comp 0 posIdent,ident_ok]⟩
  exact ((((((l.pairing z).post 0).post 1).pairing (constantMap hz)).pairing d).post 0)
def delta : Nat := corrected.choose
theorem delta_eq (x y t) : ev delta (pair (pair x y) t) =
    D (ev 1 (D x y (v 0))) hz (D x y t) := by
  unfold delta
  rw [corrected.choose_spec.2]
  dsimp only
  rw [left]
  rfl

/-- A universal annihilator obtained by quantifying the diagonal projection. -/
def killer := ev (Q 0) (pair (v 0) (v 0))
theorem kill (t : V) : D killer hz t = v 0 := by
  have e := rawCheck 0 (pair (v 0) (v 0)) t
  change D killer hz (D (v 0) (v 0) t) = v 0 at e
  rwa [diagonal] at e

/-- Storing the two ends of a discriminating equality in consecutive
    pairs reduces their separation to separation from zero. The gate sends
    zero to itself, so both first coordinates must coincide after collapse. -/
def marker := pair (pair killer killer) (pair (pair hz hz) (v 0))
theorem mark_eq : ev LL marker = killer := getL _ _
theorem mark_tail : ev LL (ev 0 marker) = hz := by
  change ev LL (D killer killer _) = _
  rw [diagonal,getL]

def data : Z2Fixed.Data V Nat where
  ev := ev
  pair := pair
  l := L
  r := an 0 ident
  d := delta
  z := v 0
  w := marker
  left := left
  right := fun x t => by rw [comp 0 posIdent,ident_ok]; exact diagonal _ _
  pos := fun i => 0<i
  posL := posE _ _
  posR := posJ 0 posIdent
  constMap := constantMap
  compose f g p := ⟨an f g,posJ _ p,comp f p⟩
  fork f g p := ⟨pn f g,posE _ _,fork p g⟩
  pass := by
    intro x t
    rw [delta_eq,diagonal,diagonal,diagonal]
  coequal := by
    intro x y f
    rw [delta_eq,delta_eq,collapse x y f]
  null := fun x y => (delta_eq x y (v 0)).trans (erase _)

theorem normalized {T} (h : data.Cong T) (a x) :
    T (ev (Q a) x) hz ↔ ∀ y, T (ev a (pair x y)) (v 0) := by
  constructor
  · intro e y
    have k : T (D (ev (Q a) x) hz (ev a (pair x y))) (D hz hz (ev a (pair x y))) :=
      h.act 0 (h.pairing (h.pairing e (h.refl _)) (h.refl _))
    rw [rawCheck,diagonal] at k
    exact h.symm k
  · intro t
    obtain ⟨y,e⟩ := pick a x
    rw [e]
    exact h.act 1 (t y)

theorem trivial {T} (h : data.Cong T) (e : T data.w data.z) (t : V) : T t data.z := by
  have a : T (ev LL marker) (ev LL (ev 0 marker)) :=
    h.act LL (h.trans e (h.symm (h.act 0 e)))
  rw [mark_eq,mark_tail] at a
  have k : T (D killer hz t) (D hz hz t) :=
    h.act 0 (h.pairing (h.pairing a (h.refl hz)) (h.refl t))
  rw [kill,diagonal] at k
  exact h.symm k
theorem different (n : ¬ Generated 2) : data.w ≠ data.z := by
  intro e
  change marker = v 0 at e
  have c : ev LL marker = ev LL (ev 0 marker) := by rw [e,fixed0]
  rw [mark_eq,mark_tail] at c
  have h := kill (v 1)
  rw [c,diagonal] at h
  exact n (show Rel 0 1 from Quotient.exact h.symm)
def enum (i : Nat) := (v (CountUp.unpair i).1,v (CountUp.unpair i).2)
theorem onto (x y : V) : ∃ i, enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩
#print axioms data
end
end Z160
