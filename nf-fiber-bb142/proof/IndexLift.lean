import DedekindNaturals
import FnCount
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open JensenNFU.TFm (scons scons_zero scons_succ)
namespace FFL.FirstOrder.FNF.FiberShift
noncomputable section
variable {M : Type} [Tarski.Structure ℒλ M] [Tarski.Structure.Eq ℒλ M] [Nonempty M]
  [hM : M↓[ℒλ] ⊧* 𝗙𝗡𝗙]
local infixl:70 " ⬝ " => App

private theorem inverseGraph (N : M) : ∃ g : M, ∀ n y, Ap g n y ↔
    ∃ m x, Mem n N ∧ Mem m N ∧ Mem x m ∧ Mem (simg x) n ∧ y = sing m := by
  have make : ∃ g, IsSet g ∧ ∀ p, Mem p g ↔ ∃ n y m x t,
      p = kp n y ∧ Mem n N ∧ Mem m N ∧ Mem x m ∧ t = simg x ∧ Mem t n ∧ y = sing m := by
    exact (BT.ex (Γ := [5,4,3]) 3 (BT.ex 3 (BT.ex 2 (BT.ex 1 (BT.ex 2
      ((kpB.sub [5,4,3] 3).and ((BT.mem 4 6 3 rfl rfl).and ((BT.mem 2 7 2 rfl rfl).and
       ((BT.mem 1 2 1 rfl rfl).and ((simgB.sub [0,1] 0).and
       ((BT.mem 0 4 2 rfl rfl).and (singB.sub [3,2] 2)))))))))))).set (fun _ => N)
  obtain ⟨g,_,hg⟩ := make
  refine ⟨g,fun n y => (hg _).trans ?_⟩
  constructor
  · rintro ⟨a,b,m,x,t,h,hn,hm,hx,rfl,ht,rfl⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨m,x,hn,hm,hx,ht,rfl⟩
  · rintro ⟨m,x,hn,hm,hx,ht,rfl⟩
    exact ⟨n,_,m,x,_,rfl,hn,hm,hx,rfl,ht,rfl⟩

private theorem uniqueSet (g : M) : ∃ U, ∀ x, Mem x U ↔ ∃! y, Ap g x y := by
  obtain ⟨U,_,hU⟩ := (BT.ex (Γ := [0,3]) 0 ((apB.sub [2,1,0] 0).and
    (BT.all 0 ((apB.sub [3,2,0] 0).imp (BT.eq 0 1 0 rfl rfl))))).set (fun _ => g)
  exact ⟨U,fun x => hU x⟩

/-- The graph is the inverse of T with its outputs raised once.
    Induction is on uniqueness of the preimage, never on the identity T n = n. -/
theorem index_lift : Le (FunctionCut.model (M:=M)).nat (simg (FunctionCut.model (M:=M)).nat) := by
  let C := FunctionCut.model (M:=M)
  let : Fact C.Infinity := ⟨FunctionCut.infinity⟩
  have isSet {x : M} (h : IsSet x) : C.isSet x := h
  have one (a : M) : C.sing a = sing a := C.ext (C.sing_isSet a) (isSet isSet_sing)
    (fun _ => C.mem_sing.trans mem_sing.symm)
  have image (a : M) : C.simg a = simg a := by
    apply C.ext (C.simg_isSet _) (isSet isSet_simg)
    intro z
    refine C.mem_simg.trans (Iff.trans ?_ mem_simg.symm)
    simp only [one]
    exact Iff.rfl
  obtain ⟨g,hg⟩ := inverseGraph C.nat
  have inv (n : C.Num) (y : M) : Ap g n.1 y ↔ ∃ m : C.Num, C.T m = n ∧ y = sing m.1 := by
    rw [hg]
    constructor
    · rintro ⟨m,x,_,hm,hx,ht,rfl⟩
      rw [← image] at ht
      exact ⟨⟨m,hm⟩,C.T_eq_of_mem hx ht,rfl⟩
    · rintro ⟨m,rfl,rfl⟩
      obtain ⟨x,hx⟩ := C.nat_nonempty m.2
      exact ⟨m.1,x,(C.T m).2,m.2,hx,by rw [← image];exact C.simg_mem_T hx,rfl⟩
  have z : C.T C.nzero = C.nzero := C.T_zero
  have s (m : C.Num) : C.T (C.nsucc m) = C.nsucc (C.T m) := by
    rw [C.nsucc_eq_add_one,C.T_succ,C.nsucc_eq_add_one]
  obtain ⟨U,hU⟩ := uniqueSet g
  have uniq (n : C.Num) : ∃! m, C.T m = n := by
    have eq (k : C.Num) : C.mem k.1 U ↔ ∃! m, C.T m = k := by
      rw [show C.mem k.1 U ↔ ∃! y, Ap g k.1 y from hU _]
      constructor
      · rintro ⟨y,hy,f⟩
        obtain ⟨m,hm,rfl⟩ := (inv k _).mp hy
        exact ⟨m,hm,fun a ha => Subtype.ext (sing_inj (f _ ((inv k _).mpr ⟨a,ha,rfl⟩)))⟩
      · rintro ⟨m,hm,f⟩
        refine ⟨_,(inv k _).mpr ⟨m,hm,rfl⟩,?_⟩
        intro y hy
        obtain ⟨t,ht,rfl⟩ := (inv k _).mp hy
        rw [f _ ht]
    apply (eq n).mp
    apply C.nat_ind (I:=U) _ _ n.2
    · refine (eq C.nzero).mpr ⟨_,z,?_⟩
      intro m hm
      rcases C.num_cases m with h|⟨k,rfl⟩
      · exact h
      · rw [s] at hm
        exact False.elim (C.nzero_ne_nsucc _ hm.symm)
    · intro k hk
      obtain ⟨t,ht,_⟩ := (hU k).mp hk
      obtain ⟨_,_,hn,_⟩ := (hg k t).mp ht
      let a : C.Num := ⟨k,hn⟩
      obtain ⟨m,hm,f⟩ := (eq a).mp hk
      refine (eq (C.nsucc a)).mpr ⟨C.nsucc m,(s m).trans (congrArg C.nsucc hm),?_⟩
      intro b hb
      rcases C.num_cases b with rfl|⟨u,rfl⟩
      · rw [z] at hb
        exact False.elim (C.nzero_ne_nsucc _ hb)
      · rw [s] at hb
        rw [f u (C.nsucc_inj hb)]
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x y h
    obtain ⟨m,_,hx,hm,_,_,rfl⟩ := (hg _ _).mp h
    exact ⟨hx,mem_simg_sing.mpr hm⟩
  · intro x hx
    obtain ⟨m,hm,_⟩ := uniq ⟨x,hx⟩
    exact ⟨_,(inv ⟨x,hx⟩ _).mpr ⟨m,hm,rfl⟩⟩
  · intro x y t hy ht
    have hx := ((hg x y).mp hy).choose_spec.choose_spec.1
    obtain ⟨m,hm,rfl⟩ := (inv ⟨x,hx⟩ y).mp hy
    obtain ⟨k,hk,rfl⟩ := (inv ⟨x,hx⟩ t).mp ht
    rw [(uniq ⟨x,hx⟩).unique hm hk]
  · intro x y t hx hy
    have ax := ((hg x t).mp hx).choose_spec.choose_spec.1
    have ay := ((hg y t).mp hy).choose_spec.choose_spec.1
    obtain ⟨m,hm,rfl⟩ := (inv ⟨x,ax⟩ _).mp hx
    obtain ⟨k,hk,e⟩ := (inv ⟨y,ay⟩ _).mp hy
    obtain rfl : m=k := Subtype.ext (sing_inj e)
    exact congrArg Subtype.val (hm.symm.trans hk)
end
end FFL.FirstOrder.FNF.FiberShift
