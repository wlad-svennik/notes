import Ground

namespace Second.Structure.Z2
open Name
variable {m : Structure} (h : m.Z2)
noncomputable section
open Classical
/-- Counterexample chosen externally. -/
def failure {A : Type} (a : A) (P : A → Prop) := if p : ∃ x, ¬ P x then p.choose else a
theorem failure_ok {A : Type} (a : A) (P : A → Prop) (e : P (failure a P)) : ∀ x, P x := by
  intro x
  by_cases k : ∃ x, ¬P x
  · rw [failure,dite_eq_left k] at e
    exact (k.choose_spec e).elim
  · exact Classical.byContradiction fun u => k ⟨x,u⟩

structure Val (m : Structure) where
  n : m.N
  s : m.S
  nums : Nat → m.N
  sets : Nat → m.S

def seed := Classical.choice h.inhabited
def val : Name → Val m
 | .z => ⟨m.z,h.seed,fun _ => m.z,fun _ => h.seed⟩
 | .s n => ⟨m.s (val n).n,h.seed,fun _ => m.z,fun _ => h.seed⟩
 | .add x y => ⟨m.add (val x).n (val y).n,h.seed,fun _ => m.z,fun _ => h.seed⟩
 | .mul x y => ⟨m.mul (val x).n (val y).n,h.seed,fun _ => m.z,fun _ => h.seed⟩
 | .cons x l => ⟨m.z,h.seed,push (val x).n (val l).nums,push (val x).s (val l).sets⟩
 | .step X _ => ⟨failure m.z (fun n => m.mem n (val X).s → m.mem (m.s n) (val X).s),
     h.seed,fun _ => m.z,fun _ => h.seed⟩
 | .spec p v t => ⟨m.z,(h.comprehension p (val v).nums (val t).sets).choose,
     fun _ => m.z,fun _ => h.seed⟩
 | .badN p v t => ⟨failure m.z (fun n => m.holds p (push n (val v).nums) (val t).sets),
     h.seed,fun _ => m.z,fun _ => h.seed⟩
 | .badS p v t => ⟨m.z,failure h.seed (fun X => m.holds p (val v).nums (push X (val t).sets)),
     fun _ => m.z,fun _ => h.seed⟩

theorem getN (v i) : (h.val (atN v i)).n = (h.val v).nums i := by
  induction v generalizing i <;> cases i <;> first | rfl | exact (by simp_all only [val,atN,push])
theorem getS (v i) : (h.val (atN v i)).s = (h.val v).sets i := by
  induction v generalizing i <;> cases i <;> first | rfl | exact (by simp_all only [val,atN,push])

def interpret : Atom → Prop
 | .eq x y => (h.val x).n = (h.val y).n
 | .mem n X => m.mem (h.val n).n (h.val X).s
 | .sat p v t => m.holds p (h.val v).nums (h.val t).sets

theorem sound : Valid h.interpret := by
  intro p r
  cases r <;> simp only [valImp,valIff,eqn,member,sat,PropFm.val,interpret,val,getN,getS,holds]
  case sym => exact Eq.symm
  case trans => exact Eq.trans
  case cs => exact congrArg m.s
  case ca => exact fun e f => by rw [e,f]
  case cm => exact fun e f => by rw [e,f]
  case ce => exact fun e => by rw [e]
  case ne => exact h.ne _
  case inj => exact h.inj _ _
  case a0 => exact h.add0 _
  case aS => exact h.addS _ _
  case m0 => exact h.mul0 _
  case mS => exact h.mulS _ _
  case ind X x =>
    exact fun a b => h.induction _ a (failure_ok m.z
      (fun n => m.mem n (h.val X).s → m.mem (m.s n) (h.val X).s) b) _
  case cmp p v t x => exact (h.comprehension p (h.val v).nums (h.val t).sets).choose_spec (h.val x).n
  case ni => exact fun a => a _
  case nw p v t =>
    exact failure_ok m.z (fun n => m.holds p (push n (h.val v).nums) (h.val t).sets)
  case si => exact fun a => a _
  case sw p v t =>
    exact failure_ok h.seed (fun X => m.holds p (h.val v).nums (push X (h.val t).sets))

include h in
theorem consistent : ¬ Refuted := not_refuted h.sound
end
end Second.Structure.Z2
