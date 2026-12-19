import FromRows
namespace Z160
open CountUp (I E)
open Cascade (fst snd smaller unI unE)
open Gate42
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
noncomputable section

structure Realization where
 D : Type
 G : (D → D) → Prop
 z : D
 w : D
 ne : z ≠ w
 H : D → D
 U : D → D
 l : D → D
 P : D → D → D
 hz : H z = z
 uz : U z = z
 left : ∀ x y, l (P x y) = x
 diag : ∀ x t, U (P (P x x) t) = t
 kill : ∀ x y t, x ≠ y → U (P (P x y) t) = z
 goodH : G H
 goodU : G U
 goodL : G l
 comp : ∀ {f g}, G f → G g → G (fun t => f (g t))
 fork : ∀ {f g}, G f → G g → G (fun t => P (f t) (g t))
 pre : ∀ x, G (P x)
 code : ∀ {f}, G f → ∃ k, ∀ x y, U (P k (H (P x y))) = f (H y)
 quant : ∀ {f}, G f → ∃ q, G q ∧ (∀ x, ∃ y, q x = H (f (P x y))) ∧
   ∀ x y, q x = z → f (P x y) = z

namespace Realization
variable (m : Realization)
structure Name where
 pt : m.D
 fn : m.D → m.D
 good : m.G fn
variable {m}
def qmap (a : m.Name) := (m.quant a.good).choose
theorem qs (a : m.Name) : m.G (qmap a) ∧ (∀ x, ∃ y, qmap a x = m.H (a.fn (m.P x y))) ∧ (∀ x y, qmap a x = m.z → a.fn (m.P x y) = m.z) := (m.quant a.good).choose_spec
def wit (a c : m.Name) := ((qs a).2.1 c.pt).choose
theorem wit_spec (a c : m.Name) : qmap a c.pt = m.H (a.fn (m.P c.pt (wit a c))) :=
 ((qs a).2.1 c.pt).choose_spec
/-- For an application to a positive name, the function slot stores
    composition. Application to zero stores a prefix map instead. -/
def combine (u : Nat) (a b : m.Name) : m.Name :=
 if u=0 then ⟨a.fn b.pt,m.P a.pt,m.pre a.pt⟩
 else ⟨a.fn b.pt, fun x => a.fn (b.fn x),m.comp a.good b.good⟩
def pair (a b : m.Name) : m.Name := ⟨m.P a.pt b.pt, fun x => m.P (a.fn x) (b.fn x),m.fork a.good b.good⟩
/-- The inner left tag zero identifies a code point. The reserved tag 1 supplies the left
    projection, while tags j ≥ 2 supply the quantifier at name j - 2. -/
def tagged (j : Nat) (a b d : m.Name) : m.Name :=
 let x := if fst j = 0 then (m.code b.good).choose else wit b a
 if j=1 then ⟨x,m.l,m.goodL⟩
 else ⟨x,qmap d,(qs d).1⟩

theorem bound (n : Nat) : fst n ≤ n ∧ snd n ≤ n := by
 cases n with
 | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
 | succ n => exact ⟨Nat.le_of_lt (smaller _ (Nat.succ_pos n)).1,Nat.le_of_lt (smaller _ (Nat.succ_pos n)).2⟩

variable (m)
def num (n : Nat) : m.Name :=
 if _h : 1 < n then
   if n%2=0 then combine (fst n) (num (snd n)) (num (fst n))
   else if snd n = 0 then tagged (fst n) (num (fst (fst n))) (num (snd (fst n))) (num (fst n - 2))
   else pair (num (snd n)) (num (fst n))
 else if n=0 then ⟨m.z,m.U,m.goodU⟩ else ⟨m.w,m.H,m.goodH⟩
termination_by n
decreasing_by all_goals have ⟨a,b⟩ := smaller n (by omega); have := bound (fst n); omega

theorem n0 : m.num 0 = ⟨m.z,m.U,m.goodU⟩ := by rw [num];rfl
theorem n1 : m.num 1 = ⟨m.w,m.H,m.goodH⟩ := by rw [num];rfl
theorem nI (a b) : (m.num (an a b)).pt = (m.num a).fn (m.num b).pt := by
 have ⟨p,q,e⟩ := unI b a
 unfold an
 by_cases u : 1<I b a
 · rw [num,dite_eq_left u,ite_eq_left e,p,q,combine]
   split <;> rfl
 · have := CountUp.le_left b a
   have := CountUp.le_right b a
   obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
   rw [show I 0 0=0 by rfl,n0]
   exact m.uz.symm
theorem nComp (a) {c} (p : 0<c) :
    (m.num (an a c)).fn = fun x => (m.num a).fn ((m.num c).fn x) := by
 have ⟨i,j,e⟩ := unI c a
 have h : 1<I c a := by have := CountUp.le_left c a; omega
 rw [an,num,dite_eq_left h,ite_eq_left e,i,j,combine,ite_eq_right (by omega)]
theorem nP {c} (a) (p : 0<c) : m.num (pn c a) = pair (m.num c) (m.num a) := by
 have ⟨i,j,e⟩ := unE a c
 unfold pn
 have u : 1<E a c := by have := CountUp.le_right a c; unfold E;omega
 rw [num,dite_eq_left u,ite_eq_right (by omega),i,j,ite_eq_right (by omega)]
theorem nt {j} (p : 0<j) : m.num (pn 0 j) = tagged j (m.num (fst j)) (m.num (snd j)) (m.num (j - 2)) := by
 have ⟨i,k,e⟩ := unE j 0
 unfold pn
 have u : 1<E j 0 := by have := CountUp.le_left j 0;unfold E; omega
 rw [num,dite_eq_left u,ite_eq_right (by omega),i,k,ite_eq_left rfl]
theorem nQ (a) : (m.num (Q a)).fn = qmap (m.num a) := by
 rw [Q,nt _ (j:=a+2) (by omega)]
 simp only [tagged,ite_eq_right (show a+2≠1 by omega),Nat.add_sub_cancel]
theorem nR {a} (p : 0<a) : (m.num (R a)).pt = (m.code (m.num a).good).choose := by
 have ⟨i,j,e⟩ := unI 0 a
 rw [R,nt _ (j:=I 0 a) (posI 0 p)]
 simp only [tagged,i,j,ite_true,ite_eq_right (show I 0 a ≠ 1 by omega)]
theorem nK {c} (p : 0<c) : (m.num (K c)).fn = m.P (m.num c).pt := by
 have ⟨i,j,e⟩ := unI 0 c
 have h : 1<I 0 c := by have := CountUp.le_right 0 c; omega
 rw [K,an,num,dite_eq_left h,ite_eq_left e,i,j,combine,ite_eq_left rfl]
theorem nW (a) {c} (p : 0<c) : (m.num (W a c)).pt = wit (m.num a) (m.num c) := by
 have ⟨i,j,e⟩ := unI c a
 rw [W,nt _ (j:=I c a) (posJ a p)]
 simp only [tagged,i,j,ite_eq_right (show c ≠ 0 by omega),ite_eq_right (show I c a ≠ 1 by omega)]
theorem nL : (m.num L).fn = m.l := by rw [L,nt _ (j:=1) (by decide)]; rfl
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
 rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
 · rw [rD,atom,same,nI,nL,nP _ _ p]; exact (m.left _ _).symm
 · rw [rK,atom,same,nI,nI,nI,nComp _ _ p]
 · rw [rF,atom,same,nI,nP _ _ p,nP _ _ (posI _ p)]
   dsimp only [pair]
   rw [nI,nI]
 · rw [rG,arrow,arrow,atom,atom,atom]
   exact fun i j => Eq.trans (Eq.symm i) j
 · rw [rJ,atom,same,nI,nI,nI,nQ,nP _ _ p,n1]
   dsimp only [pair]
   rw [nW _ _ p]
   exact (wit_spec (m.num a) (m.num c)).symm
 · rw [rM,atom,same,nI,n0,nP _ _ (posE _ _),nP _ _ (posI _ (posE _ _))]
   dsimp only [pair]
   rw [nI,nI,nI,nP _ _ p,nQ,n1,n0]
   dsimp only [pair]
   rw [m.hz]
   symm
   by_cases e : qmap (m.num a) (m.num c).pt = m.z
   · rw [e,m.diag,(qs (m.num a)).2.2 _ _ e]
   · rw [m.kill _ _ _ e]
 · rw [rB,atom,same,nI,nI,n0,nP _ _ (posE _ _),nP _ _ (posE _ _),nP _ _ p]
   dsimp only [pair]
   rw [nI,nI]
   by_cases e : (m.num c).pt = (m.num b).pt
   · rw [e]
   · rw [m.kill _ _ _ e,m.kill _ _ _ e]
 · rw [rH,arrow,atom,atom,same,same,nI,n0,nP _ _ (posE _ _),nP _ _ p]
   intro h
   dsimp only [pair]
   rw [h,m.diag]
 · rw [rL,atom,same,nI,nI,nI,nP _ _ (posE _ _),n0,n1]
   dsimp only [pair]
   rw [nI,nP _ _ p,nR _ p,n1]
   exact ((m.code (m.num c).good).choose_spec (m.num c).pt (m.num b).pt).symm
theorem ok (a b c n) (p : 0<c) (h : n ∈ kept a b c) : m.ev n := by
 by_cases e : a=0
 · have j : n ∈ chunk a b c := by simpa only [kept,ite_eq_left e] using h
   clear h e
   exact m.basic a b c n p j
 · rw [kept,ite_eq_right e,List.mem_cons] at h
   rcases h with rfl|h
   · have pa := Nat.pos_of_ne_zero e
     rw [rP,arrow,atom,atom,same,same,nI,nP _ _ pa]
     dsimp only [pair]
     rw [nK _ p]
     exact fun h => congrArg (fun x => m.P x (m.num b).pt) h.symm
   · exact m.basic a b c n p h
include m in
theorem no_two : ¬ Generated 2 := by
 have truth {n} (h : Generated n) : m.ev n := by
  induction h with
  | zero => exact (m.atom 0 0).mpr rfl
  | row a b c k p q => exact m.ok a b c k p q
  | det _ _ f g => exact (m.arrow _ _).mp f g
 intro h
 have u := (m.atom 0 1).mp (truth h)
 rw [same,n0,n1] at u
 exact m.ne u
end Realization
end
end Z160
