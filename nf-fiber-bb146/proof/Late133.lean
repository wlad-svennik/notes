import Store133
import Join133
namespace Ranked133
open Port133
open Gate42 (Generated)

def param (b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if b ≤ i then (run (seed (param b i)) (commands b i)).p else 0

def start (b i : Nat) := seed (param b i)
def beginAt (b n : Nat) : State := ⟨regs n (start b n), cursor b n⟩

theorem single {b n} (h : b ≤ n) :
    let a := walk (beginAt b n) (commands b n).length
    (a.1=true ↔ Hit (start b n) (commands b n)) ∧ a.2 = beginAt b (n+1) := by
  have g := walking ((valid initial (cursor b n)).change (start b n) rfl) n
  have eq : start b (n+1) = seed (run (start b n) (commands b n)).p := by
    rw [start,param,ite_eq_left h]
    rfl
  unfold beginAt
  rw [advanceCursor h,eq]
  exact g

theorem late {b : Nat} (p : Generated 2) : ∃ n, b ≤ n ∧ Hit (start b n) (commands b n) := by
  obtain ⟨u,hu⟩ := detects.mp p
  obtain ⟨n,v,c,hn,h⟩ := containsLate u b
  obtain ⟨a,t,d,ha,hb⟩ := hu (step (start b n) c)
  exact ⟨n,hn,c::a,t++v,d,by simp [h,ha],hb⟩

theorem allLate (b : Nat) : arrives ⟨regs b initial,b⟩ ↔ Generated 2 := by
  have pb : param b b = 0 := by
    cases b with
    | zero => rfl
    | succ b => rw [param,ite_eq_right (by omega)]
  have s : beginAt b b = ⟨regs b initial,b⟩ := by
    rw [beginAt,base,start,pb]
    rfl
  rw [← s]
  apply Port133.chain (beginAt b) (fun i => (commands b i).length) b
    (fun i _ => nonempty b i) (fun _ h => (single h).2)
  · intro i h e
    exact hit_sound (m:=start b i) ⟨zproof,zproof,by simp [start,seed]⟩ ((single h).1.mp e)
  · intro p
    obtain ⟨n,h,hg⟩ := late (b:=b) p
    exact ⟨n,h,(single h).1.mpr hg⟩
#print axioms single
#print axioms late
#print axioms allLate
end Ranked133
