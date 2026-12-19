import FromRows
namespace Z179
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
 r : D → D
 P : D → D → D
 hz : H z = z
 hw : H w = w
 idem : ∀ t, H (H t) = H t
 hp : ∀ x y, H (P x y) = P (H x) (H y)
 left : ∀ x y, l (P x y) = x
 right : ∀ x y, r (P x y) = y
 diag : ∀ x t, U (P (P x x) t) = t
 kill : ∀ x y t, x ≠ y → U (P (P x y) t) = z
 goodH : G H
 goodU : G U
 goodL : G l
 goodR : G r
 comp : ∀ {f g}, G f → G g → G (fun t => f (g t))
 fork : ∀ {f g}, G f → G g → G (fun t => P (f t) (g t))
 pre : ∀ x, G (P x)
 code : ∀ {f}, G f → ∃ k, ∀ t, U (P k (H t)) = f (H t)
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
def quoteFn (a : m.Name) : m.Name :=
 ⟨(m.code a.good).choose, qmap a, (qs a).1⟩
def app (a b : m.Name) : m.Name := ⟨a.fn b.pt, fun x => a.fn (b.fn x),m.comp a.good b.good⟩
def pair (a b : m.Name) : m.Name := ⟨m.P a.pt b.pt, fun x => m.P (a.fn x) (b.fn x),m.fork a.good b.good⟩
def tagged (j : Nat) (a b : m.Name) : m.Name :=
 if j%2 = 1 then quoteFn a
 else if snd j = 0 then ⟨m.z, m.P a.pt, m.pre a.pt⟩
 else if fst j = 0 then ⟨wit a b,m.l,m.goodL⟩ else ⟨wit a b,m.r,m.goodR⟩

theorem bound (n : Nat) : fst n ≤ n ∧ snd n ≤ n := by
 cases n with
 | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
 | succ n => exact ⟨Nat.le_of_lt (smaller _ (Nat.succ_pos n)).1,Nat.le_of_lt (smaller _ (Nat.succ_pos n)).2⟩

variable (m)
def num (n : Nat) : m.Name :=
 if _h : 1 < n then
   if n%2=0 then app (num (fst n)) (num (snd n))
   else if fst n = 0 then tagged (snd n) (num (fst (snd n))) (num (snd (snd n)))
   else pair (num (fst n)) (num (snd n))
 else if n=0 then ⟨m.z,m.H,m.goodH⟩ else ⟨m.w,m.U,m.goodU⟩
termination_by n
decreasing_by all_goals have ⟨a,b⟩ := smaller n (by omega); have := bound (snd n); omega

theorem n0 : m.num 0 = ⟨m.z,m.H,m.goodH⟩ := by rw [num];rfl
theorem n1 : m.num 1 = ⟨m.w,m.U,m.goodU⟩ := by rw [num];rfl
theorem nI (a b) : m.num (I a b) = app (m.num a) (m.num b) := by
 have ⟨p,q,e⟩ := unI a b
 by_cases u : 1<I a b
 · rw [num,dite_eq_left u,ite_eq_left e,p,q]
 · have := CountUp.le_left a b
   have := CountUp.le_right a b
   obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
   rw [show I 0 0=0 by rfl,n0,app]
   simp only [m.hz,funext m.idem]
theorem nP {c} (a) (p : 0<c) : m.num (E c a) = pair (m.num c) (m.num a) := by
 have ⟨i,j,e⟩ := unE c a
 have u : 1<E c a := by have := posI a p; unfold E;omega
 rw [num,dite_eq_left u,ite_eq_right (by omega),i,j,ite_eq_right (by omega)]
theorem nt {j} (p : 0<j) : m.num (E 0 j) = tagged j (m.num (fst j)) (m.num (snd j)) := by
 have ⟨i,k,e⟩ := unE 0 j
 have u : 1<E 0 j := by have := posJ 0 p;unfold E; omega
 rw [num,dite_eq_left u,ite_eq_right (by omega),i,k,ite_eq_left rfl]
theorem nQ (a) : m.num (Q a) = quoteFn (m.num a) := by
 have ⟨i,j,e⟩ := unE a 0
 rw [Q,nt _ (posE _ _),tagged,ite_eq_left e,i]
theorem nK {c} (p : 0<c) : (m.num (K c)).fn = m.P (m.num c).pt := by
 have ⟨i,j,e⟩ := unI c 0
 rw [K,nt _ (posI _ p),tagged,ite_eq_right (by omega),ite_eq_left j,i]
theorem nW (a) {c} (p : 0<c) : (m.num (W a c)).pt = wit (m.num a) (m.num c) := by
 have ⟨i,j,e⟩ := unI a c
 rw [W,nt _ (posJ _ p),tagged,ite_eq_right (by omega),ite_eq_right (by omega),i,j]
 split <;> rfl
theorem nL : (m.num L).fn = m.l := by rw [L,nt _ (posJ _ (by decide))]; rfl
theorem nR : (m.num R).fn = m.r := by rw [R,nt _ (posJ _ (by decide))]; rfl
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
 rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
 · rw [rO,atom,same,nI,nP _ _ p]; dsimp only [app]; rw [nR]; exact m.right _ _
 · rw [rN,atom,same,nI,n1,nP _ _ (posE _ _),nP _ _ p,n0]
   change m.z = m.U (m.P (m.P (m.num c).pt (m.num b).pt) m.z)
   by_cases e : (m.num c).pt = (m.num b).pt
   · rw [e,m.diag]
   · rw [m.kill _ _ _ e]
 · rw [rM,atom,same,nI,n1,nP _ _ (posE _ _),nP _ _ (posI _ (posE _ _)),nI,nI,nP _ _ p,nQ,n0]
   change m.z = m.U (m.P (m.P (qmap (m.num a) (m.num c).pt) m.z)
     ((m.num a).fn (m.P (m.num c).pt (m.num b).pt)))
   by_cases e : qmap (m.num a) (m.num c).pt = m.z
   · rw [e,m.diag,(qs (m.num a)).2.2 _ _ e]
   · rw [m.kill _ _ _ e]
 · rw [rL,atom,same,nI,nI,nI,nP _ _ (posE _ _),nI,nQ,n1,n0]
   exact ((m.code (m.num a).good).choose_spec (m.num c).pt).symm
 · rw [rK,atom,same,nI,nI,nI,nI];rfl
 · rw [rJ,atom,same,nI,nQ,nI,nI,nP _ _ p,app,app,app,pair,nW _ _ p,n0]
   exact wit_spec (m.num a) (m.num c)
 · rw [rI,atom,same,nI]; dsimp only [app]; rw [nK _ p,nP _ _ p];rfl
 · rw [rH,atom,same,nI,n1,nP _ _ (posE _ _),nP _ _ p]; exact (m.diag _ _).symm
 · rw [rG,arrow,arrow,atom,atom,atom]
   exact fun i j => Eq.trans (Eq.symm i) j
 · rw [rF,atom,same,nI,nP _ _ p,nP _ _ (posI _ p),nI,nI];rfl
 · rw [rE,atom,same,nI,n0,n1]; exact m.hw.symm
 · rw [rD,atom,same,nI]; dsimp only [app]; rw [nL,nP _ _ p]; exact (m.left _ _).symm
 · rw [rC,arrow,atom,atom,same,same,nI,nI]
   exact fun i => congrArg (m.num a).fn i
 · rw [rB,atom,same,nI,nI,n1,nP _ _ (posE _ _),nP _ _ (posE _ _),nP _ _ p,nI,nI]
   dsimp only [app,pair]
   by_cases e : (m.num c).pt = (m.num b).pt
   · rw [e]
   · rw [m.kill _ _ _ e,m.kill _ _ _ e]
 · rw [rA,atom,same,nI,nP _ _ p,nP _ _ (posJ _ p),nI,nI,n0]
   exact m.hp _ _
theorem ok (a b c n) (p : 0<c) (h : n ∈ kept a b c) : m.ev n := by
 by_cases e : a=0
 · have j : n ∈ chunk a b c := by simpa only [kept,ite_eq_left e] using h
   clear h e
   exact m.basic a b c n p j
 · rw [kept,ite_eq_right e,List.mem_cons] at h
   rcases h with rfl|h
   · rw [rP,arrow,atom,atom,same,same,nP _ _ p,nP _ _ (Nat.pos_of_ne_zero e)]
     exact fun h => congrArg (fun x => m.P x (m.num b).pt) h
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
end Z179
