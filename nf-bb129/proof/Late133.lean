import Epoch142
import Join133
namespace Ranked133
open Gate42 (Generated)
open Epoch
open FixedFields (Q)
set_option maxHeartbeats 2000000

/-- Each finite script occurs after a single loading instruction. -/
theorem coverage (b : Nat) (u : Word) :
    ∃ i v c, (seq b i).script = c :: (u ++ v) := by
  obtain ⟨z,g,h,hz⟩ := padded u (b+1)
  let k := serialAt z u
  have before : (track b).n 0 < Q k - CountUp.pair 0 k + 3*k := by
    change b < Q k - CountUp.pair 0 k + 3*k
    change b+1 ≤ k at h
    omega
  obtain ⟨i,_,eq⟩ := TenMachines.Crossing.reaches (bounds b k g) before
  change (seq b i).x = Q k at eq
  have p := (seq b i).correct
  rw [eq] at p
  obtain ⟨v,f⟩ := deliverAt (u:=u) (z:=z) rfl hz p
  exact ⟨i,v,load k,f⟩

theorem late {b : Nat} (p : Generated 2) :
    ∃ i, Hit (seed (seq b i).p) (seq b i).script := by
  obtain ⟨u,hu⟩ := detects.mp p
  obtain ⟨i,v,c,e⟩ := coverage b u
  obtain ⟨a,t,d,ha,hb⟩ := hu (step (seed (seq b i).p) c)
  exact ⟨i,c::a,t++v,d,by simp [e,ha],hb⟩

theorem allLate (b : Nat) : Port133.arrives ⟨regs b initial,b⟩ ↔ Generated 2 := by
  change Port133.arrives (seq b 0).entry ↔ Generated 2
  apply Port133.chain (fun i => (seq b i).entry) (fun i => (seq b i).script.length) 0
    (fun i _ => (seq b i).positive) (fun i _ => (seq b i).single.2)
  · intro i _ e
    exact hit_sound (m:=seed (seq b i).p) ⟨zproof,zproof,by simp [seed]⟩
      ((seq b i).single.1.mp e)
  · intro p
    obtain ⟨i,hg⟩ := late (b:=b) p
    exact ⟨i,Nat.zero_le _,(seq b i).single.1.mpr hg⟩

#print axioms coverage
#print axioms allLate
end Ranked133
