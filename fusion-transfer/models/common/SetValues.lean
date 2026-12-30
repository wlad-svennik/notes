import Bundle
import ZAxioms
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def graphSetoid (P : Type) [World P] [Slices P] : Setoid {a : P // Good a} where
  r a b := EqG a.val b.val
  iseqv := ⟨fun _ => EqG.refl _,fun e => EqG.symm e,fun e f => EqG.trans e f⟩
def V (P : Type) [World P] [Slices P] := Quotient (graphSetoid P)
def obj (a : P) (h : Good a) : V P := Quotient.mk _ ⟨a,h⟩
theorem hasRep (x : V P) : ∃ a, ∃ h : Good a, obj a h = x := by
  induction x using Quotient.ind with
  | _ a => exact ⟨a.val,a.property,rfl⟩
def rep (x : V P) : P := choose (hasRep x)
theorem valid (x : V P) : Good (rep x) := choose (choose_spec (hasRep x))
theorem rep_id (x : V P) : obj (rep x) (valid x) = x := choose_spec (choose_spec (hasRep x))
theorem obj_eq {a b : P} {ha : Good a} {hb : Good b} :
    obj a ha = obj b hb ↔ EqG a b :=
  ⟨fun e => Quotient.exact (s:=graphSetoid P) e,fun e => Quotient.sound (s:=graphSetoid P) e⟩
theorem rep_obj (a : P) (h : Good a) : EqG (rep (obj a h)) a := obj_eq.mp (rep_id _)
theorem eq_rep {x : V P} {a : P} {h : Good a} :
    x=obj a h ↔ EqG (rep x) a := by
  rw [← obj_eq (ha:=valid x) (hb:=h),rep_id]
def mem (x y : V P) := Bel (rep x) (rep y)
theorem mem_obj {x : V P} {a : P} {h : Good a} :
    mem x (obj a h) ↔ Bel (rep x) a :=
  ⟨fun i => Bel.resp i (EqG.refl _) (rep_obj _ _),
    fun i => i.resp (EqG.refl _) (rep_obj _ _).symm⟩
theorem obj_mem {x : V P} {a : P} {h : Good a} :
    mem (obj a h) x ↔ Bel a (rep x) :=
  ⟨fun i => Bel.resp i (rep_obj _ _) (EqG.refl _),
    fun i => i.resp (rep_obj _ _).symm (EqG.refl _)⟩
theorem member {x : V P} {a : P} {h : Good a} :
    mem x (obj a h) ↔ ∃ u, ∃ c : Kid a u, x=obj u (h.kid c) := by
  simp only [mem_obj,eq_rep,Bel,exists_prop]
theorem child {x a : V P} :
    mem x a ↔ ∃ u, ∃ c : Kid (rep a) u, x=obj u ((valid a).kid c) := by
  simp only [mem,eq_rep,Bel,exists_prop]

theorem assemble {X : P → Prop} (s : Small X) (t : Test X) (g : ∀ i, X i → Good i) (j : Joint X) :
    ∃ w : V P, ∀ y, mem y w ↔ ∃ i, ∃ h : X i, y=obj i (g i h) := by
  obtain ⟨w,h,e⟩ := bundle s t g j
  refine ⟨obj w h, fun y => ?_⟩
  simp only [mem_obj,e,eq_rep,exists_prop]
theorem ext (a b : V P) (e : ∀ x, mem x a ↔ mem x b) : a=b := by
  suffices EqG (rep a) (rep b) from by
    simpa only [rep_id] using (obj_eq (ha:=valid a) (hb:=valid b)).mpr this
  apply EqG.ext
  constructor
  · intro u h
    exact obj_mem.mp ((e (obj u ((valid a).kid h))).mp (obj_mem.mpr h.bel))
  · intro v h
    obtain ⟨u,j,t⟩ := obj_mem.mp ((e (obj v ((valid b).kid h))).mpr (obj_mem.mpr h.bel))
    exact ⟨u,j,t.symm⟩

theorem empty : ∃ a : V P, ∀ x, ¬ mem x a := by
  obtain ⟨a,e⟩ := assemble (X:=fun _ : P => False)
    ((singleton k).mono (fun _ h => h.elim)) (show Test (fun _ : P => False) from const (bit False)) (fun _ h => h.elim) (oneJoint k (fun _ h => h.elim))
  exact ⟨a,fun x h => by obtain ⟨_,i,_⟩ := (e x).mp h;exact i⟩

theorem pairing (a b : V P) : ∃ w, ∀ x, mem x w ↔ x=a ∨ x=b := by
  have j : Joint (fun i => i=rep a ∨ i=rep b) := by
    apply ((smallFld (l (rep a))).union (smallFld (l (rep b)))).mono
    rintro _ ⟨_,(rfl|rfl),h⟩
    · exact .inl h
    · exact .inr h
  obtain ⟨w,e⟩ := assemble ((singleton (rep a)).union (singleton (rep b)))
    (tor (teq input (const _)) (teq input (const _)))
    (by rintro _ (rfl|rfl); exact valid a;exact valid b) j
  refine ⟨w,fun x => (e x).trans ?_⟩
  constructor
  · rintro ⟨_,(rfl|rfl),rfl⟩
    · exact .inl (rep_id _)
    · exact .inr (rep_id _)
  · rintro (rfl|rfl)
    · exact ⟨_,.inl rfl,(rep_id _).symm⟩
    · exact ⟨_,.inr rfl,(rep_id _).symm⟩

theorem unionV (a : V P) : ∃ w, ∀ x, mem x w ↔ ∃ y, mem y a ∧ mem x y := by
  let Y (z) := ∃ i, Kid (rep a) i ∧ Kid i z
  have e (z) (m : Y z) : l z=l (rep a) := by
    obtain ⟨_,i,j⟩ := m;exact (kidL j).trans (kidL i)
  have s : Small Y := by
    apply (image (smallFld (l (rep a))) (join (const (l (rep a))) input)).mono
    rintro _ ⟨i,h,u,g,rfl⟩
    rw [kidL h] at g ⊢
    exact ⟨_,g.1,rfl⟩
  have t : Test (fun z => ∃ i, Kid (rep a) i ∧ Kid i z) := by graph_test
  obtain ⟨w,e⟩ := assemble s t (by rintro _ ⟨i,h,k⟩;exact ((valid a).kid h).kid k) (oneJoint _ e)
  refine ⟨w,fun x => (e x).trans ?_⟩
  constructor
  · rintro ⟨v,⟨u,h,k⟩,rfl⟩
    exact ⟨obj u ((valid a).kid h),obj_mem.mpr h.bel,member.mpr ⟨_,k,rfl⟩⟩
  · rintro ⟨y,i,j⟩
    obtain ⟨u,h,rfl⟩ := child.mp i
    obtain ⟨v,k,rfl⟩ := member.mp j
    exact ⟨v,⟨u,h,k⟩,rfl⟩

theorem foundation (a : V P) (h : ∃ x, mem x a) :
    ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨_,⟨u,c,rfl⟩,e⟩ := (show Bel (rep z) (rep a) from hz)
  have m := tBel (join (const (l (rep a))) input) (const (rep a))
  obtain ⟨v,f,i,j⟩ := (valid a).1.min m ⟨u,c.1,(show Kid (rep a) (pair (l (rep a)) u)
    from ⟨u,c,rfl⟩).bel⟩
  have hv := good_pair.mpr ⟨(valid a).1,f⟩
  refine ⟨_,(obj_mem (h:=hv)).mpr i,?_⟩
  intro y k
  obtain ⟨b,l,rfl⟩ := member.mp k
  obtain ⟨w,hw,rfl⟩ := kid_pair.mp l
  exact fun h => j _ hw.1 hw (obj_mem.mp h)

end
end Internal
