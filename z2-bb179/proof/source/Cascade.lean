import Init
namespace Cascade
def ap (x y : Nat) := (x+y)*(x+y+1)+2*y
local infixl:70 " ⋆ " => ap
def h (x y) := y ⋆ x + 1
def H (x) := h x 0
def K (x) := 0 ⋆ H x
def T (x y) := H x ⋆ y
def i := T 1 1
def look (x y) := T (x ⋆ h y x) (y ⋆ h y x)
structure Rows (r : Nat → Nat → Prop) : Prop where
  lift : ∀ x y z t, 0 < x → y ≤ z → r y x → r (y ⋆ t) (K (x ⋆ t) ⋆ z)
  abst : ∀ x y c b, 0 < y → x ≤ c → r x y →
    r (c ⋆ H y ⋆ (b ⋆ x)) (1 ⋆ c ⋆ b ⋆ y)
  diag : ∀ x y, 0 < x → r y (T x x ⋆ y)
  ext : ∀ x y u, 0 < x → 0 < u →
    r y u → r x u → r y x
  lens : ∀ x y u, 0 < x → r (look x y ⋆ (u ⋆ y)) (T x y ⋆ (u ⋆ x))
theorem lower (x y) : x+y ≤ x ⋆ y := by
  have e : x+y ≤ (x+y)*(x+y+1) := by
    simpa using Nat.mul_le_mul_left (x+y) (show 1 ≤ x+y+1 by omega)
  unfold ap
  omega
theorem l (x y) : x ≤ x ⋆ y := Nat.le_trans (Nat.le_add_right _ _) (lower _ _)
theorem rgt (x y) : y ≤ x ⋆ y := Nat.le_trans (Nat.le_add_left _ _) (lower _ _)
theorem pl {x} (y) (p : 0<x) : 0 < x ⋆ y := Nat.lt_of_lt_of_le p (l x y)
theorem pr (x) {y} (p : 0<y) : 0 < x ⋆ y := Nat.lt_of_lt_of_le p (rgt x y)
theorem ph (x) : 0 < H x := Nat.succ_pos _
theorem pk (x) : 0 < K x := pr _ (ph _)
theorem hbig (x) : x ≤ H x := Nat.le_trans (rgt 0 x) (Nat.le_succ _)
variable {r : Nat → Nat → Prop} (v : Rows r)
local infix:50 " ≈ₙ " => r
include v

theorem common {x y z} (p : 0<x) (q : 0<y) (f : y ≈ₙ x) (g : z ≈ₙ x) : z ≈ₙ y :=
 v.ext y z x q p g f
theorem refl {x} (p : 0<x) : x ≈ₙ x :=
 common v (pl _ (pl _ (ph 1))) p (v.diag 1 x (by decide)) (v.diag 1 x (by decide))
theorem sym {x y} (p : 0<x) (q : 0<y) (f : x ≈ₙ y) : y ≈ₙ x :=
 common v q p f (refl v q)
theorem tr {x y z} (_p : 0<x) (q : 0<y) (s : 0<z) (f : x ≈ₙ y) (g : y ≈ₙ z) : x ≈ₙ z :=
 common v q s (sym v q s g) f
theorem fn {x y} (p : 0<x) (q : 0<y) (f : x ≈ₙ y) (t) : x ⋆ t ≈ₙ y ⋆ t := by
 have b := pl (x ⋆ y) (pk (y ⋆ t))
 exact tr v (pl _ p) b (pl _ q) (v.lift _ _ _ t q (l x y) f)
    (sym v (pl _ q) b (v.lift _ _ _ t q (rgt x y) (refl v q)))
theorem large {x z} (p : 0<x) (b : x ≤ z) (t) : K (x ⋆ t) ⋆ z ≈ₙ x ⋆ t :=
  sym v (pl _ p) (pl _ (pk _)) (v.lift _ _ _ _ p b (refl v p))
structure Eqn (r : Nat → Nat → Prop) (x y : Nat) : Prop where
  pos : 0<x
  right : 0<y
  rel : r x y
local infix:50 " ≃ₙ " => Eqn r
theorem rev {x y} (p : x ≃ₙ y) : y ≃ₙ x := ⟨p.right,p.pos,sym v p.pos p.right p.rel⟩
theorem cat {x y z} (p : x ≃ₙ y) (q : y ≃ₙ z) : x ≃ₙ z :=
 ⟨p.pos,q.right,tr v p.pos p.right q.right p.rel q.rel⟩
theorem app {x y} (p : x ≃ₙ y) (t) : x ⋆ t ≃ₙ y ⋆ t :=
 ⟨pl _ p.pos,pl _ p.right,fn v p.pos p.right p.rel t⟩
theorem const {x z} (p : 0<x) (b : x ≤ z) (t) : K (x ⋆ t) ⋆ z ≃ₙ x ⋆ t :=
 ⟨pl _ (pk _),pl _ p,large v p b t⟩
variable (no : ¬r 0 1)
theorem boundEq {x y f c} (p : 0<y) (fpos : 0<f)
  (b : x ≤ c) (g : r x y) :
  c ⋆ H y ⋆ (f ⋆ x) ≃ₙ 1 ⋆ c ⋆ f ⋆ y :=
 ⟨pr _ (pl _ fpos),pr _ p,v.abst _ _ _ _ p b g⟩
omit v in
theorem pi : 0 < i := pl _ (ph _)
theorem id {x} (p : 0<x) : i ⋆ x ≃ₙ x :=
 rev v ⟨p,pl _ pi,v.diag _ x (by decide)⟩
theorem compare {x y z f} (p : 0<y) (fpos : 0<f)
  (b : i ≤ y) (g : r x y) (q : r z y) :
  f ⋆ x ≃ₙ f ⋆ z := by
 let n := i ⋆ (x ⋆ z)
 let c := K (i ⋆ K i) ⋆ n
 have xc : x ≤ c := Nat.le_trans (l x z) (Nat.le_trans (rgt _ _) (rgt _ _))
 have zc : z ≤ c := Nat.le_trans (rgt x z) (Nat.le_trans (rgt _ _) (rgt _ _))
 have cy : c ⋆ H y ≃ₙ i :=
    cat v (app v (cat v (const v pi (l _ _) (K i)) (id v (pk _))) _)
          (const v (ph 1) (Nat.le_trans (l _ _) (Nat.le_trans b (hbig y))) 1)
 have Q (a) : c ⋆ H y ⋆ (f ⋆ a) ≃ₙ f ⋆ a :=
    cat v (app v cy _) (id v (pl _ fpos))
 exact cat v (rev v (Q _)) (cat v (boundEq v p fpos xc g)
   (cat v (rev v (boundEq v p fpos zc q)) (Q _)))
theorem arg {x y} (e : x ≃ₙ y) {a} (pa : 0<a) : a ⋆ x ≃ₙ a ⋆ y := by
 have w := rev v (cat v (const v pi (l i y) y) (id v e.right))
 exact compare v w.right pa (Nat.le_trans (l i y) (rgt _ _)) (cat v e w).rel w.rel
def e0 := T i i ⋆ 0
omit v in
theorem pe : 0 < e0 := pl _ (pl _ (ph _))
theorem zero {a} (p : 0<a) : a ⋆ 0 ≃ₙ a ⋆ e0 :=
 compare v pe p (Nat.le_trans (rgt _ _) (l _ _)) (v.diag i 0 pi) (refl v pe)
theorem ka {x y} (p : 0<x) (q : 0<y) (t) : K (x ⋆ t) ⋆ y ≃ₙ x ⋆ t := by
 have e := cat v (const v pi (l i (x ⋆ y)) y) (id v q)
 have b := Nat.le_trans (l x y) (Nat.le_trans (rgt i (x ⋆ y)) (rgt (K (i ⋆ y)) _))
 exact cat v (rev v (arg v e (pk _))) (const v p b t)
theorem kp {x y} (p : 0<x) (q : 0<y) : K (i ⋆ x) ⋆ y ≃ₙ x :=
 cat v (ka v pi q x) (id v p)
theorem ab {x c} (p : 0<x) (b : x ≤ c) (a) :
  1 ⋆ c ⋆ a ⋆ x ≃ₙ c ⋆ H x ⋆ (a ⋆ x) :=
 rev v ⟨pr _ (pr _ p),pr _ p,v.abst _ _ _ _ p b (refl v p)⟩
theorem unbound {x c} (p : 0<x) (q : 0<c) (a) :
  1 ⋆ c ⋆ a ⋆ x ≃ₙ c ⋆ H x ⋆ (a ⋆ x) := by
 have e := kp v q p
 have f := app v (app v (arg v e (show 0<1 from by decide)) a) x
 have g := app v (app v e (H x)) (a ⋆ x)
 exact cat v (rev v f) (cat v (ab v p (rgt _ _) a) g)
omit v in
theorem lookpos (x y) : 0 < look x y := pl _ (ph _)
theorem lens {x y u} (p : 0<x) (_q : 0<y) (_g : 0<u) :
 look x y ⋆ (u ⋆ y) ≃ₙ T x y ⋆ (u ⋆ x) :=
 ⟨pl _ (lookpos _ _),pl _ (pl _ (ph _)),v.lens x y u p⟩
theorem reflect {x y z} (p : 0<x) (q : 0<y) (g : 0<z) :
 look x y ⋆ z ≃ₙ T x y ⋆ z :=
 cat v (arg v (rev v (kp v g q)) (lookpos _ _))
  (cat v (lens v p q (pk (i ⋆ z))) (arg v (kp v g p) (pl y (ph x))))
include no in
theorem pairSep : ¬r e0 1 :=
  fun e => no (common v pe (show 0<1 by decide) (sym v pe (by decide) e) (v.diag i 0 pi))
theorem witness {x y} (p : 0<x) (q : 0<y)
    (eq : y ⋆ h y x ≃ₙ x ⋆ h y x) : y ≃ₙ x := by
 have g {t} (pt : 0<t) : look x y ⋆ t ≃ₙ t :=
   cat v (app v (arg v eq (ph (x ⋆ h y x))) t)
     (rev v ⟨pt,pl _ (pl _ (ph _)),v.diag _ t eq.right⟩)
 have a := cat v (g (pl y pi)) (id v q)
 have b := cat v (rev v (reflect v p q (pl x pi))) (cat v (g (pl x pi)) (id v p))
 exact cat v (rev v a) (cat v (lens v p q pi) b)
theorem point {x y} (p : 0<x) (q : 0<y)
    (eq : ∀ z, 0<z → x ⋆ z ≃ₙ y ⋆ z) : x ≃ₙ y :=
 witness v q p (eq _ (Nat.succ_pos _))
theorem applytest {x y} (p : 0<x) (q : 0<y) :
    1 ⋆ i ⋆ K (i ⋆ x) ⋆ y ≃ₙ H y ⋆ x :=
 cat v (unbound v q pi _) (cat v (app v (id v (ph y)) _) (arg v (kp v p q) (ph y)))
theorem hcon {x y} (e : x ≃ₙ y) : H x ≃ₙ H y := by
 apply point v (ph _) (ph _)
 intro z pz
 exact cat v (rev v (applytest v pz e.pos))
    (cat v (arg v e (pl _ (pl i (show 0<1 by decide)))) (applytest v pz e.right))
theorem zfn {x} (p : 0<x) : 0 ⋆ x ≃ₙ e0 ⋆ x :=
  ⟨pr _ p,pl _ pe,common v (pl e0 (pk _)) (pl _ pe)
    (v.lift e0 e0 e0 x pe (Nat.le_refl _) (refl v pe))
    (v.lift e0 0 e0 x pe (Nat.zero_le _) (v.diag i 0 pi))⟩
theorem kk {x y} (p : 0<x) (q : 0<y) : K x ⋆ y ≃ₙ x := by
 have a := arg v (hcon v (rev v (id v p))) pe
 have b := cat v (zfn v (ph x)) (cat v a (rev v (zfn v (ph (i ⋆ x)))))
 exact cat v (app v b y) (kp v p q)
#print axioms pairSep
#print axioms arg
#print axioms lens
#print axioms unbound
#print axioms reflect
#print axioms witness
#print axioms kk
end Cascade
