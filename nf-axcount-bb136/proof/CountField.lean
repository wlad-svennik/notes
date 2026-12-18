import CountBridge
import NFUJensen
import CompactNF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite

namespace CompactCount
noncomputable section
variable {V : Type} [SetStructure V]

def Next (n m : V) := JensenNFU.IsSuccN (fun x y : V => x ∈ y) n m

def Raise (n m : V) : Prop :=
  ∃ x y, x ∈ n ∧ y ∈ m ∧ ∀ s, s ∈ y ↔ ∃ a, a ∈ x ∧ ∀ z, z ∈ s ↔ z = a

structure Field (V : Type) [SetStructure V] where
  D : V
  zero : V
  succ : V → V
  start : zero ∈ D
  step : ∀ n, n ∈ D → succ n ∈ D
  omitZero : ∀ n, zero ≠ succ n
  inj : ∀ n m, n ∈ D → m ∈ D → succ n = succ m → n = m
  next : ∀ n m, n ∈ D → (Next n m ↔ m = succ n)
  raise : ∀ n m, n ∈ D → m ∈ D → (Raise n m ↔ n = m)

theorem field [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
    (hc : JensenNFU.Counting (fun x y : V => x ∈ y)) : Nonempty (Field V) := by
  have hI := models_nfui_of_models_nf hT
  have hU : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨 :=
    models_theory_iff.mpr fun σ hσ => models_theory_iff.mp hI σ (Or.inl hσ)
  obtain ⟨e,he⟩ := SetTheory.exists_empty hU
  let M := modelOfJensenNFU hU e he
  haveI : Fact M.Infinity :=
    ⟨modelOfJensenNFU_infinity hU e he (models_theory_iff.mp hI _ (Or.inr rfl))⟩
  have fix : ∀ n : M.Num, M.T n = n := M.counting_iff_T.mp hc
  refine ⟨⟨M.nat, M.zero, M.succ, M.zero_mem_nat, fun _ h => M.succ_mem_nat h,
    M.zero_ne_succ, fun _ _ h k => M.succ_inj h k, ?_, ?_⟩⟩
  · intro n m hn
    change JensenNFU.IsSuccN M.mem n m ↔ m = M.succ n
    exact ⟨M.eq_succ_of_isSuccN (M.exists_omit hn),fun h => h.symm ▸ M.isSuccN_succ n⟩
  · intro n m hn hm
    change (∃ x y, M.mem x n ∧ M.mem y m ∧
      ∀ s, M.mem s y ↔ ∃ a, M.mem a x ∧ ∀ z, M.mem z s ↔ z = a) ↔ n = m
    constructor
    · rintro ⟨x,y,hx,hy,hs⟩
      have e : y = M.simg x := by
        refine M.ext (M.isSet_of_mem_nat hm hy) (M.simg_isSet x) fun s => ?_
        rw [hs, M.mem_simg]
        exact exists_congr fun a => and_congr Iff.rfl M.eq_sing_iff
      rw [e] at hy
      have b := M.T_eq_of_mem (m := ⟨n,hn⟩) (n := ⟨m,hm⟩) hx hy
      rw [fix] at b
      exact congrArg Subtype.val b
    · rintro rfl
      obtain ⟨x,hx⟩ := M.nat_nonempty hn
      have hs := M.simg_mem_T (m := ⟨n,hn⟩) hx
      rw [fix] at hs
      refine ⟨x,M.simg x,hx,hs,fun s => ?_⟩
      rw [M.mem_simg]
      exact exists_congr fun a => and_congr Iff.rfl M.eq_sing_iff.symm

end
end CompactCount
#print axioms CompactCount.field
