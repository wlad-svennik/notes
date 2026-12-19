import Arithmetic158
import Language

namespace Z158.World
open Second
variable (m : World)
set_option maxHeartbeats 2000000
noncomputable section
abbrev Num := {x : m.D // m.num x}
def Z : m.Num := ⟨_,m.num0⟩
def S (x : m.Num) : m.Num := ⟨_,m.numS x.property⟩

def out {F} (h : m.total F) (x : m.Num) : m.Num :=
  ⟨_,(h x x.property).choose_spec.1⟩
theorem spec {F} (h : m.total F) (x : m.Num) : F x (m.out h x) :=
  (h x x.property).choose_spec.2.1
theorem iffOut {F} (h : m.total F) (x y : m.Num) : m.out h x = y ↔ F x y := by
  constructor
  · rintro rfl; exact m.spec h x
  · exact fun e => Subtype.ext ((h x x.property).choose_spec.2.2 _ y.property e).symm

def ar : Structure where
 N := m.Num
 S := m.D
 z := m.Z
 s := m.S
 add x := m.out (m.plus x.property)
 mul x := m.out (m.times x.property)
 mem x c := m.read c x

def trueAt : Fm → (Nat → m.D) → (Nat → m.D) → Prop
 | .eq i j, v, _ => v i = v j
 | .zero i, v, _ => v i = m.zero
 | .succ i j, v, _ => m.s (v i) = v j
 | .add i j k, v, _ => m.add (v i) (v j) (v k)
 | .mul i j k, v, _ => m.mul (v i) (v j) (v k)
 | .mem i j, v, t => m.read (t j) (v i)
 | .neg p, v, t => ¬trueAt p v t
 | .and p q, v, t => trueAt p v t ∧ trueAt q v t
 | .allN p, v, t => ∀ x, m.num x → trueAt p (push x v) t
 | .allS p, v, t => ∀ X, trueAt p v (push X t)

theorem defTruth (p : Fm) {v t : m.D → Nat → m.D}
    (a : ∀ i, m.Reg (fun x => v x i)) (b : ∀ i, m.Reg (fun x => t x i)) :
    m.Test (fun x => m.trueAt p (v x) (t x)) := by
  induction p generalizing v t with
  | eq i j => exact m.equal (a i) (a j)
  | zero i => exact m.equal (a i) (m.const _)
  | succ i j => exact m.equal (m.sD (a i)) (a j)
  | add i j k => exact m.addD (a i) (a j) (a k)
  | mul i j k => exact m.mulD (a i) (a j) (a k)
  | mem i j => exact m.mem (b j) (a i)
  | neg _ ih => exact m.neg (ih a b)
  | and _ _ ih kh => exact m.conj (ih a b) (kh a b)
  | allN p ih =>
    simp only [trueAt]
    refine m.all (m.imp (m.numD m.snd) (ih (v:=fun x => push (m.r x) (v (m.l x)))
      (t:=fun x => t (m.l x)) ?_ (fun i => m.comp (b i) m.fst)))
    rintro (_|i)
    · exact m.snd
    · exact m.comp (a i) m.fst
  | allS p ih =>
    simp only [trueAt]
    refine m.all (ih (v:=fun x => v (m.l x)) (t:=fun x => push (m.r x) (t (m.l x)))
      (fun i => m.comp (a i) m.fst) ?_)
    rintro (_|i)
    · exact m.snd
    · exact m.comp (b i) m.fst

theorem extend (x : m.Num) (v : Nat → m.Num) :
    (fun i => (push x v i).val) = push x.val (fun i => (v i).val) := by
  funext i; cases i <;> rfl

theorem truth (p : Fm) (v : Nat → m.Num) (t : Nat → m.D) :
    m.ar.holds p v t ↔ m.trueAt p (fun i => (v i).val) t := by
  induction p generalizing v t with
  | eq i j => exact ⟨fun e => congrArg Subtype.val e,Subtype.ext⟩
  | zero i => exact ⟨fun e => congrArg Subtype.val (show v i = m.Z from e),fun h => show v i = m.Z from Subtype.ext h⟩
  | succ i j => exact ⟨fun e => congrArg Subtype.val (show m.S (v i) = v j from e),fun h => show m.S (v i) = v j from Subtype.ext h⟩
  | add i j k => exact m.iffOut (m.plus (v i).property) _ _
  | mul i j k => exact m.iffOut (m.times (v i).property) _ _
  | mem => rfl
  | neg _ ih => exact not_congr (ih v t)
  | and _ _ ih jh => exact and_congr (ih v t) (jh v t)
  | allN p ih =>
    have h (x : m.Num) := ih (push x v) t
    simp only [m.extend] at h
    constructor
    · exact fun f x hx => (h ⟨x,hx⟩).mp (f _)
    · exact fun f x => (h x).mpr (f _ x.property)
  | allS p ih => exact forall_congr' (fun x => ih v (push x t))

theorem arithmetic : m.ar.Z2 where
  inhabited := ⟨m.z⟩
  ne := fun n e => m.s_ne n.property.1 (congrArg Subtype.val (show m.S n = m.Z from e))
  inj := fun a b e => Subtype.ext (m.s_inj a.property.1 b.property.1 (congrArg Subtype.val (show m.S a = m.S b from e)))
  add0 a := (m.iffOut (m.plus a.property) m.Z a).mpr (m.iter0 a.property _)
  addS a b := by
    have h := m.plus a.property
    apply (m.iffOut h (m.S b) (m.S (m.out h b))).mpr
    exact m.iterS b.property (m.out h b).property (m.S (m.out h b)).property (m.spec h b) rfl
      (fun _ _ e => e.symm)
  mul0 a := (m.iffOut (m.times a.property) m.Z m.Z).mpr (m.iter0 m.num0 _)
  mulS a b := by
    have h := m.times a.property
    have k := m.plus (m.out h b).property
    apply (m.iffOut h (m.S b) (m.out k a)).mpr
    exact m.iterS b.property (m.out h b).property (m.out k a).property (m.spec h b) (m.spec k a)
      (k a.val a.property).choose_spec.2.2
  induction c base step x := m.ind (m.mem (m.const c) m.input) base
    (fun y hy => step ⟨y,hy⟩) x.property
  comprehension p v t := by
    have d := m.defTruth p (v:=fun x => push x (fun i => (v i).val))
      (t:=fun _ => t) (by rintro (_|i); exact m.input; exact m.const _) (fun _ => m.const _)
    obtain ⟨c,h⟩ := m.code d
    refine ⟨c,fun x => ?_⟩
    have a := m.truth p (push x v) t
    rw [m.extend x v] at a
    exact (h x.val x.property.1).trans a.symm
end
end Z158.World

theorem Z158.model_of_nonhalting_rules (n : ¬ Gate42.Generated 2) :
    ∃ m : Second.Structure, m.Z2 := by
  obtain ⟨d⟩ := Z158.universe_of_no_two n
  exact ⟨d.ar,d.arithmetic⟩
#print axioms Z158.model_of_nonhalting_rules
