import RawModel
namespace Upper
open CountUp (I E)
open Cascade (fst snd smaller unI unE)
open Gate42 RawModel
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section

/-- The hypotheses on the class of trees in the upper direction. The function
    predicate G selects a family closed under the operations used by names. -/
structure Realization where
 D : Type
 G : (D → D) → Prop
 z : D
 w : D
 ne : z ≠ w
 P : D → D → D
 U : D → D
 r : D → D
 goodU : G U
 goodR : G r
 rz : r z = z
 comp : ∀ {f g}, G f → G g → G (fun x => f (g x))
 fork : ∀ {f g}, G f → G g → G (fun x => P (f x) (g x))
 pre : ∀ x, G (P x)
 R : D → D → D
 H : D → D
 d : D → D → D → D
 Rdef : ∀ s x, r (P x s) = R s x
 Hdef : ∀ x, R w x = H x
 ddef : ∀ x y t, U (P (P y x) t) = d x y t
 diagonal : ∀ x t, d x x t = t
 collapse : ∀ x y f, G f → d x y (f y) = d y x (f x)
 tag : ∀ s x y, U (P (R s w) (P x y)) = x
 dist : ∀ s x y, R s (P x y) = P (R s x) (R s y)
 sample : ∀ x, ∃ a, H x = R (H a) x
 code : ∀ {f}, G f → ∃ k, ∀ x, R (H x) k = R (H x) (f (H x))
 lower : ∀ x t, R (H x) x = d (R (H x) x) (H x) t
 quant : ∀ {f}, G f → ∃ q, G q ∧ ∀ x y,
    f (P x (q x)) = d (f (P x (q x))) (f (P x y)) (f (P x y))

namespace Realization
variable (m : Realization)
structure Name where
 pt : m.D
 fn : m.D → m.D
 good : m.G fn
variable {m}
def qmap (a : m.Name) := (m.quant a.good).choose
theorem qs (a : m.Name) : m.G (qmap a) ∧ ∀ x y,
    a.fn (m.P x (qmap a x)) = m.d (a.fn (m.P x (qmap a x))) (a.fn (m.P x y)) (a.fn (m.P x y)) :=
 (m.quant a.good).choose_spec

def combine (_u : Nat) (a b : m.Name) : m.Name :=
 ⟨a.fn b.pt, fun x => a.fn (b.fn x),m.comp a.good b.good⟩
def pair (a b : m.Name) : m.Name :=
 ⟨m.P a.pt b.pt, fun x => m.P (a.fn x) (b.fn x),m.fork a.good b.good⟩
def kslot (a b c : m.Name) : m.Name :=
 ⟨a.fn b.pt,m.P c.pt,m.pre c.pt⟩
def tagged (j : Nat) (b c : m.Name) : m.Name :=
 ⟨if j%2=1 then (m.sample b.pt).choose else (m.code b.good).choose, qmap c, (qs c).1⟩

theorem bound (n : Nat) : fst n ≤ n ∧ snd n ≤ n := by
 cases n with
 | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
 | succ n => exact ⟨Nat.le_of_lt (smaller _ (Nat.succ_pos n)).1,Nat.le_of_lt (smaller _ (Nat.succ_pos n)).2⟩

variable (m)
def num (n : Nat) : m.Name :=
 if _h : 1 < n then
   if n%2=0 then
     if fst n = 0 then kslot (num (snd n)) (num (fst n)) (num (snd n - 1))
     else combine (fst n) (num (snd n)) (num (fst n))
   else if snd n = 0 then tagged (fst n) (num (if (fst n)%2=1 then snd (fst n) else fst (fst n))) (num (fst n - 1))
   else pair (num (snd n)) (num (fst n))
 else if n=0 then ⟨m.z,m.r,m.goodR⟩ else ⟨m.w,m.U,m.goodU⟩
termination_by n
decreasing_by all_goals have ⟨a,b⟩ := smaller n (by omega); have := bound (fst n); have := (bound (snd n)).1; have := (bound (fst n)).1; have := (bound (fst n)).2; first | omega | split <;> omega

theorem n0 : m.num 0 = ⟨m.z,m.r,m.goodR⟩ := by rw [num];rfl
theorem n1 : m.num 1 = ⟨m.w,m.U,m.goodU⟩ := by rw [num];rfl
theorem nI (a b) : (m.num (an a b)).pt = (m.num a).fn (m.num b).pt := by
 have ⟨p,q,e⟩ := unI b a
 unfold an
 by_cases u : 1<I b a
 · rw [num,dite_eq_left u,ite_eq_left e,p,q]
   split <;> rfl
 · have := CountUp.le_left b a
   have := CountUp.le_right b a
   obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
   rw [show I 0 0=0 by rfl,n0]
   exact m.rz.symm
theorem nComp (a) {c} (p : 0<c) :
    (m.num (an a c)).fn = fun x => (m.num a).fn ((m.num c).fn x) := by
 have ⟨i,j,e⟩ := unI c a
 have h : 1<I c a := by have := CountUp.le_left c a; omega
 rw [an,num,dite_eq_left h,ite_eq_left e,i,j,ite_eq_right (Nat.ne_of_gt p),combine]
theorem nP {c} (a) (p : 0<c) : m.num (pn c a) = pair (m.num c) (m.num a) := by
 have ⟨i,j,e⟩ := unE a c
 unfold pn
 have u : 1<E a c := by have := CountUp.le_right a c; unfold E;omega
 rw [num,dite_eq_left u,ite_eq_right (by omega),i,j,ite_eq_right (by omega)]
theorem nt {j} (p : 0<j) : m.num (pn 0 j) = tagged j (m.num (if j%2=1 then snd j else fst j)) (m.num (j-1)) := by
 have ⟨i,k,e⟩ := unE j 0
 unfold pn
 have u : 1<E j 0 := by have := CountUp.le_left j 0;unfold E; omega
 rw [num,dite_eq_left u,ite_eq_right (by omega),i,k,ite_eq_left rfl]

theorem nK (a) : (m.num (K a)).fn = m.P (m.num a).pt := by
 have ⟨j,k,e⟩ := unI 0 (Nat.succ a)
 have h : 1<I 0 (Nat.succ a) := by
   have := CountUp.le_right 0 (Nat.succ a)
   omega
 rw [K,an,num,dite_eq_left h,ite_eq_left e,j,k,ite_eq_left rfl]
 rfl
theorem nL (a) : (m.num (L a)).pt = (m.code (m.num a).good).choose := by
 have ⟨i,_,e⟩ := unI a 1
 have p : 0 < I a 1 := posI a onepos
 rw [L,nt _ p]
 simp only [tagged,e,ite_eq_right (by decide : (0:Nat) ≠ 1),i]
theorem nQ (a) : (m.num (Q a)).fn = qmap (m.num a) := by
 rw [Q,nt _ (Nat.succ_pos a)]
 rfl
theorem nT {c} (_p : 0<c) : (m.num (T c)).pt = (m.sample (m.num c).pt).choose := by
 have ⟨_,j,e⟩ := unE 0 c
 rw [T,nt _ (j:=E 0 c) (Nat.succ_pos _)]
 simp only [tagged,e,ite_true,j]
theorem nPair {x} (y) (px : 0<x) : (m.num (pn x y)).pt = m.P (m.num x).pt (m.num y).pt := by
 rw [m.nP _ px];rfl
theorem nR (s) {x} (px : 0<x) :
    (m.num (RawModel.R s x)).pt = m.R (m.num s).pt (m.num x).pt := by
 rw [RawModel.R,nI,n0,nPair _ _ px]
 exact m.Rdef _ _
theorem nH {x} (px : 0<x) : (m.num (RawModel.H x)).pt = m.H (m.num x).pt := by
 rw [RawModel.H,nR _ _ px,n1]
 exact m.Hdef _
theorem nD (x) {y} (t) (py : 0<y) :
    (m.num (RawModel.d x y t)).pt = m.d (m.num x).pt (m.num y).pt (m.num t).pt := by
 rw [RawModel.d,nI,n1,nPair _ _ (posE _ _),nPair _ _ py]
 exact m.ddef _ _ _
def same (a b) := (m.num a).pt = (m.num b).pt
def ev (n : Nat) : Prop :=
 if _p : 0<n then
   if n%2=0 then m.same (fst n) (snd n)
   else (ev (fst n) → ev (snd n))
 else m.same 0 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem atom (x y) : m.ev (I x y) ↔ m.same x y := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   rw [z,ev];rfl
 · rw [ev,dite_eq_left (by omega),ite_eq_left e,p,q]
theorem arrow (x y) : m.ev (E x y) ↔ (m.ev x → m.ev y) := by
 have ⟨p,q,e⟩ := unE x y
 rw [ev,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]

theorem basic (a b c n) (p : 0<c) (h : n ∈ chunk a b c) : m.ev n := by
 simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
 · change m.ev (I (an (pn c a) b) (pn (an c b) (an a b)))
   rw [atom,same,nI,nP _ _ p,nPair _ _ (posI _ p),nI,nI]
   rfl
 · let u := RawModel.H c
   let v := RawModel.R u c
   change m.ev (I v (RawModel.d v u b))
   rw [atom,same,nD _ _ _ (posR _ _)]
   unfold v u
   rw [nR _ _ p,nH _ p]
   exact m.lower _ _
 · change m.ev (E (I b c) (I (an (K b) a) (pn c a)))
   rw [arrow,atom,atom,same,same,nI,nK,nPair _ _ p]
   exact fun e => congrArg (fun t => m.P t (m.num a).pt) e
 · change m.ev (I (an (an a c) b) (an a (an c b)))
   rw [atom,same,nI,nComp _ _ p,nI,nI]
 · change m.ev (E (I b c) (I a (RawModel.d b c a)))
   rw [arrow,atom,atom,same,same,nD _ _ _ p]
   intro e
   rw [e,m.diagonal]
 · change m.ev (I (pn (RawModel.R b c) (RawModel.R b (an a c))) (RawModel.R b (pn c (an a c))))
   rw [atom,same,nPair _ _ (posR _ _),nR _ _ p,nR _ _ (posJ _ p),nR _ _ (posE _ _),nPair _ _ p]
   exact (m.dist _ _ _).symm
 · rw [rRow5,arrow,atom,arrow,atom,atom,same,same,same]
   exact fun x y => y.trans x.symm
 · change m.ev (I (RawModel.H c) (RawModel.R (RawModel.H (T c)) c))
   rw [atom,same,nH _ p,nR _ _ p,nH _ (posE _ _),nT _ p]
   exact (m.sample _).choose_spec
 · let q := an b (pn c (an (Q b) c))
   let e := an b (pn c a)
   change m.ev (I q (RawModel.d q e e))
   rw [atom,same,nD _ _ _ (posJ _ (posE _ _))]
   unfold q e
   rw [nI,nPair _ _ p,nI _ (Q b) c,nQ,nI,nPair _ _ p]
   exact (qs _).2 _ _
 · change m.ev (I (an 1 (pn (RawModel.tag b) (pn c a))) c)
   rw [atom,same,nI,n1,nPair _ _ (posR _ _),nPair _ _ p,nR _ _ onepos,n1]
   exact m.tag _ _ _
 · change m.ev (I (RawModel.R (RawModel.H c) (an a (RawModel.H c))) (RawModel.R (RawModel.H c) (L a)))
   rw [atom,same,nR _ _ (posJ _ (posR _ _)),nR _ _ (posE _ _),nI _ a (RawModel.H c),nH _ p,nL]
   exact ((m.code (m.num a).good).choose_spec _).symm

theorem ok (a b c n) (p : 0<c) (h : n ∈ kept a b c) : m.ev n := by
 by_cases e : a=0
 · have j : n ∈ chunk a b c := by simpa only [kept,ite_eq_left e] using h
   exact m.basic a b c n p j
 · rw [kept,ite_eq_right e,List.mem_cons] at h
   rcases h with rfl|h
   · have pa := Nat.pos_of_ne_zero e
     change m.ev (I (RawModel.d a c (an b c)) (RawModel.d c a (an b a)))
     rw [atom,same,nD _ _ _ p,nD _ _ _ pa,nI,nI]
     exact m.collapse _ _ _ (m.num b).good
   · exact m.basic a b c n p h

theorem sound {n} (h : Generated n) : m.ev n := by
 induction h with
 | zero => exact (m.atom 0 0).mpr rfl
 | row a b c k p q => exact m.ok a b c k p q
 | det _ _ f g => exact (m.arrow _ _).mp f g

include m in
theorem no_two : ¬ Generated 2 := by
 intro h
 have a : m.ev (I 0 1) := m.sound h
 rw [atom,same,n0,n1] at a
 exact m.ne a
end Realization
end
#print axioms Realization.no_two
end Upper
