import SelfRules
import Gate42
import Chain145
import Gap
namespace Gate42
open CountUp (I E)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def rel (x y) := Generated (I x y)
theorem get (a b c n) (p : 0<c) (q : n ∈ chunk a b c) : Generated n := by
 apply Generated.row a b c _ p
 unfold kept
 split
 · exact q
 · exact List.mem_cons_of_mem _ q
/-- Direct calculation on the raw relation before passing to Weak.Raw. -/
theorem common {x y z} (h : rel x y) (k : rel x z) (px : 0<x) (p : 0<z) : rel y z :=
 Generated.det (Generated.det (Generated.row x y z (rX x y z) p (by simp [kept,Nat.ne_of_gt px])) h) k

theorem diag139 {b c} (h : rel b c) (pc : 0<c) (a) :
    rel (I (Fresh.tst c b) a) a :=
 Generated.det (get a b c (rD a b c) pc (by simp [chunk])) h

theorem appl139 {b c} (h : rel b c) {u} (pu : 0<u) : rel (I b u) (I c u) :=
 Generated.det (get b c u (rF b c u) pu (by simp [chunk])) h

theorem refl139 {x : Nat} (px : 0<x) : rel x x := by
 have k : rel (I (Fresh.constF 1) 1) 1 := get 1 0 1 (rK 1 0 1) (Nat.succ_pos _) (by simp [chunk])
 have h := diag139 (common k k (by decide) (Nat.succ_pos _)) (Nat.succ_pos _) x
 exact common h h (by exact Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.succ_pos _))))) px

theorem sym139 {x y} (h : rel x y) (px : 0<x) : rel y x :=
 common h (refl139 px) px px

theorem cat139 {x y z} (h : rel x y) (g : rel y z) (px : 0<x) (py : 0<y) (pz : 0<z) :
    rel x z :=
 common (sym139 h px) g (by assumption) pz

theorem arg {b c} (h : rel b c) (pc : 0<c) (a) : rel (I a b) (I a c) := by
 let w := E (Fresh.tst c b) a
 have pw : 0<w := Nat.succ_pos _
 have l := get a b c (rL a b c) pc (by simp [chunk])
 have ht := diag139 h pc (I a c)
 have eq := appl139 h pw
 have pbw : 0<I b w := Nat.zero_lt_of_lt (Tiny.right _ pw)
 have pcw : 0<I c w := Nat.zero_lt_of_lt (Tiny.right _ pw)
 have hd := diag139 (sym139 eq pbw) pbw (I a b)
 have p : 0<I (Fresh.tst (I b w) (I c w)) (I a b) := Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.succ_pos _))))
 have q : 0<I a c := Nat.zero_lt_of_lt (Tiny.right _ pc)
 exact common hd (cat139 l ht p (Nat.zero_lt_of_lt (Tiny.right _ q)) q) p q
theorem rows : SelfRules.Raw rel := by
 constructor
 · intro x u p q
   exact Or.inl (get u 0 x (rK u 0 x) p (by simp [chunk]))
 · intro x y u p q t
   refine ⟨E (I (E 0 x) y) u,Nat.succ_pos _,?_⟩
   exact Or.inl (Or.inr (get u y x (rL u y x) p (by simp [chunk])))
 · intro x d e p q
   exact Or.inr (get e d x (rG e d x) p (by simp [chunk]))
 · intro x y u p q f g
   exact Generated.det (get u y x (rD u y x) p (by simp [chunk])) f
 · intro x y u _ q f _
   exact Or.inl (Generated.det (get x y u (rF x y u) q (by simp [chunk])) f)
 · intro x y u p q f g
   exact common g f p q

end Gate42
