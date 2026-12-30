import RankPort
import RankCross
import RankBuild
import TinyCache142

namespace RankField
open CountUp (pair unpair pair_unpair I E fields)
open FixedFields (half tail lower)
open Ranked133 (M seed regs feed gen gen_front)
open TenMachines.Crossing (Run)
set_option maxHeartbeats 2500000

theorem cap_first (k u : Nat) {d : Nat} (hd : d < k+1) :
    (feed 0 (gen 0 u k ++ [E 0 0,0])).h ≠ E 0 d := by
  obtain ⟨l,e⟩ := gen_front 0 u k
  rw [e,Nat.zero_add]
  intro h
  change Gate42.rF 0 u (k+1) = E 0 d at h
  have v := (Cascade.unE (I 0 u) (I (I 0 (k+1)) (I u (k+1)))).2.1
  rw [←show Gate42.rF 0 u (k+1) = E (I 0 u) (I (I 0 (k+1)) (I u (k+1))) from rfl,
    h,(Cascade.unE 0 d).2.1] at v
  have := CountUp.le_right u (k+1)
  have := CountUp.le_right (I 0 (k+1)) (I u (k+1))
  omega

theorem Ends.cap {k x w r d} (p : Ends (seed (k+1)) (pair (d+1) x) w r)
    (limit : x ≤ k+1) : (exec (seed (k+1)) w).t ≤ tail x := by
  obtain ⟨v,rfl,q⟩ := p.peel rfl
  rw [exec,seed,ax]
  rw [seed,ax] at q
  have z : (tick (feed 0 (gen 0 d k ++ [E 0 0,0])) (read x)).t = 0 := by
    cases f : read x with
    | zero => simp [feed]
    | succ b =>
      have e := cap_first k d (d:=b) (by have := shrink x;omega)
      simp [feed] at e ⊢
      exact fun h => (e h).elim
  cases q with
  | last => rw [exec,exec,z];omega
  | more _ a =>
    rw [exec]
    have b := a.bound
    rwa [z,Nat.zero_add] at b

theorem unpair_self (x : Nat) : x = pair (read x) (tail x) := (pair_unpair x).symm

/-- A MAN in an epoch without a preceding load can only occur at a
diagonal end. Two such commands from x ≤ n force the next field positive. -/
theorem third_nonzero {x n : Nat} (lo : x ≤ n) (e : read x = 0)
    (f : read (n+1+tail x) = 0) :
    read (n+1+1+tail (n+1+tail x)) ≠ 0 := by
  let y := n+1+tail x
  let z := n+1+1+tail y
  intro g
  have ux := unpair_self x
  have uy := unpair_self y
  have uz := unpair_self z
  rw [e] at ux
  change read y = 0 at f
  change read z = 0 at g
  rw [f] at uy
  rw [g] at uz
  have hy : y = n+1+tail x := rfl
  have hz : z = n+1+1+tail y := rfl
  have inc (i j : Nat) (h : i ≤ j) : pair 0 i ≤ pair 0 j :=
    lower _ _ _ _ (by omega) h
  have inc1 : tail x < tail y := by
    by_cases h : tail y ≤ tail x
    · have := inc _ _ h;omega
    · omega
  have inc2 : tail y < tail z := by
    by_cases h : tail z ≤ tail y
    · have := inc _ _ h;omega
    · omega
  have gap : pair 0 (tail y+1) = pair 0 (tail y) + tail y + 2 := by
    rw [base 0 (tail y+1),Nat.zero_add,next_base]
    rw [base 0 (tail y),Nat.zero_add]
    omega
  have := inc (tail y+1) (tail z) inc2
  omega

structure Epoch where
  n : Nat
  x : Nat
  p : Nat

namespace Epoch
def script (e : Epoch) := (play (seed e.p) e.x).1
def residue (e : Epoch) := (play (seed e.p) e.x).2
def finalReg (e : Epoch) := exec (seed e.p) e.script
def next (e : Epoch) : Epoch :=
  ⟨e.n+1+e.finalReg.t,e.n+1+e.residue,e.finalReg.p⟩
def entry (e : Epoch) : Port133.State := ⟨regs e.n (seed e.p),e.x⟩

theorem correct (e : Epoch) : Ends (seed e.p) e.x e.script e.residue :=
  valid _ _

theorem positive (e : Epoch) : 0 < e.script.length := by
  have a {m x w r} (h : Ends m x w r) : 0 < w.length := by cases h <;> simp
  exact a e.correct

theorem single (e : Epoch) :
    let a := RankPort.walk e.entry e.script.length
    (a.1=true ↔ Hit (seed e.p) e.script) ∧ a.2=e.next.entry :=
  RankPort.walking e.correct e.n

theorem envelope (e : Epoch) (h : e.x ≤ 2*e.n) : e.next.x ≤ 2*e.next.n := by
  have := e.correct.residue
  have := half e.x
  simp only [next]
  omega

/-- Between two loads, at most two MAN steps can consume the reserve. -/
structure Stable (e : Epoch) : Prop where
  size : 1 ≤ e.n
  envelope : e.x ≤ 2*e.n
  rank : e.n ≤ e.p
  slack : (e.n+2 ≤ e.p ∧ e.x ≤ e.n) ∨
    (e.n+1 ≤ e.p ∧ (read e.x = 0 → read (e.n+1+tail e.x) ≠ 0)) ∨ read e.x ≠ 0

theorem man_only (e : Epoch) (h : read e.x = 0) :
    e.residue=tail e.x ∧ e.finalReg.t=0 ∧ e.finalReg.p=e.p := by
  have z := e.correct
  rw [unpair_self e.x,h] at z
  exact z.seed_man

theorem load_only {e : Epoch} (g : Stable e) (h : read e.x ≠ 0) :
    e.residue=0 ∧ e.finalReg.t ≤ tail (tail e.x) ∧ 4*e.p ≤ e.finalReg.p := by
  have l := g.rank
  have a := g.size
  have cap : tail e.x ≤ e.p := by have := half e.x;have := g.envelope;omega
  have z := e.correct
  obtain ⟨k,hk⟩ : ∃ k, e.p=k+1 := ⟨e.p-1,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, read e.x=d+1 := ⟨read e.x-1,by omega⟩
  rw [unpair_self e.x,hd,hk] at z
  rw [finalReg,hk]
  rw [hk] at cap
  exact ⟨(z.seed_ax cap).1,z.cap cap,(z.seed_ax cap).2.2⟩

theorem Stable.next {e : Epoch} (g : Stable e) : Stable e.next := by
  obtain ⟨a,b,c,d⟩ := g
  refine ⟨by simp only [Epoch.next];omega,e.envelope b,?_,?_⟩
  · by_cases h : read e.x = 0
    · obtain ⟨_,t,p⟩ := e.man_only h
      simp only [Epoch.next];rcases d with h1|h2|h3 <;> omega
    · obtain ⟨_,t,p⟩ := load_only ⟨a,b,c,d⟩ h
      have := half e.x
      have := half (tail e.x)
      simp only [Epoch.next];omega
  · by_cases h : read e.x = 0
    · obtain ⟨r,t,p⟩ := e.man_only h
      simp only [Epoch.next,r,t,p,Nat.add_zero]
      rcases d with ⟨d,f⟩ | ⟨d,f⟩ | d
      · exact Or.inr (Or.inl ⟨by omega,third_nonzero f h⟩)
      · exact Or.inr (Or.inr (f h))
      · exact False.elim (d h)
    · obtain ⟨r,t,p⟩ := load_only ⟨a,b,c,d⟩ h
      have := half e.x
      have := half (tail e.x)
      left
      simp only [Epoch.next];constructor <;> omega

def seq (b : Epoch) : Nat → Epoch
  | 0 => b
  | i+1 => (seq b i).next

def track (b : Epoch) : Run where
  n i := (seq b i).n
  w i := (seq b i).x
  r i := (seq b i).residue
  t i := (seq b i).finalReg.t
  nextN _ := rfl
  nextW _ := rfl

theorem inside {b : Epoch} (g : Stable b) (i : Nat) : Stable (seq b i) := by
  induction i with
  | zero => exact g
  | succ i ih => exact ih.next

theorem bounds {b : Epoch} (init : Stable b) {k : Nat} (g : Guard k) (hk : 8192 ≤ k) :
    Window (track b) k := by
  refine ⟨hk,fun i => (inside init i).envelope,?_,?_,?_,?_⟩
  · intro i h
    change (seq b i).n ≤ target k at h
    change (seq b i).finalReg.t ≤ k/16
    have lim := second_tail (x:=(seq b i).x) hk (by have := (inside init i).envelope;omega)
    by_cases q : read (seq b i).x = 0
    · rw [((seq b i).man_only q).2.1];omega
    · have := (load_only (inside init i) q).2.1
      omega
  · intro i _
    by_cases q : read (seq b i).x = 0
    · exact Or.inr ⟨show read (seq b i).x ≤ 1 by omega,((seq b i).man_only q).1⟩
    · left
      change (seq b i).residue ≤ _
      rw [(load_only (inside init i) q).1]
      omega
  · intro i lo hi
    have eq : (seq b i).x = target k - (target k - (track b).w i) :=
      (Nat.sub_sub_self hi).symm
    apply (load_only (inside init i) _).1
    rw [eq]
    have le : target k - (track b).w i ≤ k := by omega
    unfold target at *
    rw [Ranked133.shift_pair _ _ _ le,read_pair]
    omega
  · intro i lo hi
    have eq : (seq b i).x = target k - (target k - (track b).w i) :=
      (Nat.sub_sub_self (Nat.le_of_lt hi)).symm
    have p := (seq b i).correct
    have a := (inside init i).rank
    have z := (inside init i).size
    obtain ⟨j,hj⟩ : ∃ j, (seq b i).p=j+1 := ⟨(seq b i).p-1,by omega⟩
    rw [eq,hj] at p
    change (seq b i).finalReg.t=0 ∨ 4*(1+(seq b i).finalReg.t) ≤ _
    rw [finalReg,hj]
    exact gradual g (by omega) (by omega) p

theorem late {b : Epoch} (init : Stable b) (p : Built 2) :
    ∃ i, Hit (seed (seq b i).p) (seq b i).script := by
  obtain ⟨u,hit⟩ := detects p
  obtain ⟨z,g,h,hz⟩ := padded u (b.n+8192)
  let k := fields u z
  change b.n+8192 ≤ k at h
  have before : (track b).n 0 < target k - k := by
    change b.n < target k - k
    have := CountUp.left_le (2*k+3) 0
    rw [boundary]
    omega
  obtain ⟨i,eq⟩ := (bounds init (k:=k) g (by omega)).reaches before
  change (seq b i).x = target k at eq
  have r := inside init i
  have cap : k ≤ (seq b i).p := by
    have a := r.rank
    have b := r.envelope
    have := spacious (k+3) k
    unfold target at eq
    omega
  obtain ⟨j,hj⟩ : ∃ j, (seq b i).p=j+1 := ⟨(seq b i).p-1,by omega⟩
  refine ⟨i,?_⟩
  have e := (seq b i).correct
  rw [eq,hj] at e
  rw [hj]
  exact deliver (u:=u) (z:=z) rfl hz (by omega) e hit

theorem regular {b : Epoch} (init : Stable b) :
    (RankPort.arrives b.entry → Gate42.Generated 2) ∧
    (Built 2 → RankPort.arrives b.entry) := by
  let P := ∃ i, Hit (seed (seq b i).p) (seq b i).script
  have rule : RankPort.arrives b.entry ↔ P := by
    apply RankPort.chain (fun i => (seq b i).entry) (fun i => (seq b i).script.length) 0
      (fun i _ => (seq b i).positive) (fun i _ => (seq b i).single.2)
    · intro i _ e
      exact ⟨i,(seq b i).single.1.mp e⟩
    · rintro ⟨i,hg⟩
      exact ⟨i,Nat.zero_le _,(seq b i).single.1.mpr hg⟩
  refine ⟨?_,fun h => rule.mpr (late init h)⟩
  intro h
  obtain ⟨i,e⟩ := rule.mp h
  exact sound (m:=seed (seq b i).p) ⟨Ranked133.zproof,Ranked133.zproof,by simp [seed]⟩ e

#print axioms Stable.next
#print axioms late
#print axioms regular
end Epoch
end RankField

