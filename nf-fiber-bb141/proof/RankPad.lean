import RankSweep
namespace RankField
open CountUp (E)
open Ranked133 (M gen feed)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

inductive Tiles : Nat → List Nat → Prop
  | nil : Tiles 0 []
  | cons {x n l} (p : 3 ≤ x) (q : Tiles n l) : Tiles (n+1) (x::0::l)

theorem Tiles.value {n v} (p : Tiles n v) : cash v=n := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    simp only [cash_cons,gain_high a,show gain 0=0 from rfl,ih]
    omega

theorem header {x} (h : 3 ≤ x) : 3 ≤ E 0 x := by
  have := CountUp.le_right 0 x
  unfold E;omega

/-- Each additional burst inserts an active marker followed by a zero.
The pair may depend on the previous marker, but its weight is one. -/
theorem pads (n : Nat) :
    ∃ u y z v, 3 ≤ y ∧ 3 ≤ z ∧ Tiles n v ∧ ∀ t s,
      exec ⟨t,s,0,1⟩ u = ⟨0,z::(v ++ 1::t::s),y,0⟩ := by
  induction n with
  | zero =>
    obtain ⟨y,z,hy,hz,a⟩ := burst_ok 0 0
    exact ⟨burst 0,y,z,[],hy,hz,.nil,a⟩
  | succ n ih =>
    obtain ⟨u,y,z,v,hy,hz,e,a⟩ := ih
    obtain ⟨y',z',hy',hz',b⟩ := burst_ok 0 z
    refine ⟨u ++ 0::burst 0,y',z',E 0 z::0::v,hy',hz',.cons (header hz) e,?_⟩
    intro t s
    rw [cat,a,exec,man,gain_high hy]
    exact b _ _

theorem slots (n : Nat) :
    ∃ u y v, 3 ≤ y ∧ Tiles n v ∧ ∀ t s,
      exec ⟨t,s,0,1⟩ u = ⟨0,0::(v ++ 1::t::s),y,0⟩ := by
  obtain ⟨u,y,z,v,hy,hz,e,a⟩ := pads n
  obtain ⟨y',z',hy',hz',b⟩ := burst_ok 0 z
  refine ⟨u ++ 0::(burst 0 ++ [1,1]),E 0 z,v,header hz,e,?_⟩
  intro t s
  rw [cat,a,exec,man,gain_high hy,cat]
  change exec (exec ⟨0,v ++ 1::t::s,z,0+1⟩ (burst 0)) [1,1] = _
  rw [b]
  simp [exec]

theorem init_slots (n : Nat) :
    ∃ u y v, 3 ≤ y ∧ Tiles n v ∧ ∀ h s, 3 ≤ h →
      exec ⟨0,0::s,h,0⟩ u = ⟨0,0::(v ++ 1::0::s),y,0⟩ := by
  obtain ⟨u,y,v,hy,e,a⟩ := slots n
  refine ⟨0::u,y,v,hy,e,?_⟩
  intro h s hi
  rw [exec,man,gain_high hi]
  exact a _ _

/-- Request an arbitrary positive pending rank. -/
theorem argument (k : Nat) :
    ∃ w : Script, ∀ h s, 3 ≤ h → exec ⟨0,0::s,h,0⟩ w = ⟨0,s,0,k+1⟩ := by
  cases k with
  | zero => exact ⟨[0],fun h s hi => by simp [exec,gain_high hi]⟩
  | succ k =>
    obtain ⟨u,y,z,v,hy,hz,e,a⟩ := pads k
    let q := v ++ [1]
    refine ⟨0 :: (u ++ 1::pass (q.length+1)),?_⟩
    intro h s hi
    rw [exec,man,gain_high hi,cat]
    change exec (exec ⟨0,s,0,1⟩ u) _ = _
    rw [a,exec,mode,ite_self]
    have d := discard 0 0 q s z 0
    have hc : 0+cash (z::q)=k+1+1 := by
      simp only [q,cash_cons,cash_append,gain_high hz,e.value,cash_nil,show gain 1=1 from rfl]
      omega
    rw [hc] at d
    unfold q at d
    rw [List.append_assoc,List.cons_append,List.nil_append] at d
    exact d

#print axioms argument
end RankField

