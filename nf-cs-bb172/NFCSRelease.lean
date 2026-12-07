import FullNFCSAutonomous
import FullNFCS166
import Fixed167FirstOrder
import NFCSCompactCalibration
import NFCSMahlo
import OnHead171FirstOrder
import ThreeMarkComparison

open FFL FFL.FirstOrder
namespace NFCS.Release
open Binary

/-! In each statement the transition table on the left is read directly from
the distributed five-column machine file. State 0 is the starting state. -/

theorem blank172 :
    Halts (binaryTable% (include_str "../machines/NF_CS_172_blank.tm")) ⟨0,0,0⟩ ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←blank172_published]
  exact blank172_halts_iff_nfcs_refutes

theorem marked171 :
    Halts (binaryTable% (include_str "../machines/NF_CS_171_one_mark.tm")) ⟨0,1,0⟩ ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←marked171_published]
  exact marked171_halts_iff_nfcs_refutes

theorem ten166 :
    (∃ n, Halts (binaryTable% (include_str "../machines/NF_CS_166_ten_rows.tm")) (proofInput n n)) ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←ten166_published]
  exact ten166_halts_iff_nfcs_refutes

theorem nine166 :
    (∃ n, Halts (binaryTable% (include_str "../machines/NF_CS_166_nine_rows.tm")) (proofInput n n)) ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←nine166_published]
  exact nine166_halts_iff_nfcs_refutes

theorem ten167 :
    (∃ n, Halts (binaryTable% (include_str "../machines/NF_CS_167_fixed_header.tm")) (Fixed167.input n)) ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←fixed167_published, ←ten167_published]
  exact Fixed167.ten167_halts_iff_nfa

theorem nine167 :
    (∃ n, Halts (binaryTable% (include_str "../machines/NF_CS_167_nine_rows.tm")) (Fixed167.input n)) ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←nine167_published]
  exact Fixed167.nine167_halts_iff_nfa

theorem ten166_compact :
    (∃ n, Halts (binaryTable% (include_str "../machines/NF_CS_166_ten_rows.tm"))
        (proofInput n (Compact.blocks n))) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←ten166_published]
  exact Compact.ten166_compact_halts_iff_nfcs_refutes

theorem nine166_compact :
    (∃ n, Halts (binaryTable% (include_str "../machines/NF_CS_166_nine_rows.tm"))
        (proofInput n (Compact.blocks n))) ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←nine166_published]
  exact Compact.nine166_compact_halts_iff_nfcs_refutes

theorem onHead171 :
    Halts (binaryTable% (include_str "../machines/NF_CS_171_on_head.tm")) ⟨0,0,1⟩ ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  NFCS.onHead171_halts_iff_nfcs_refutes

theorem threeMarks171 :
    Halts (binaryTable% (include_str "../machines/NF_CS_171_three_marks.tm")) ⟨0,7,0⟩ ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  Triple.three_marks_iff_blank.trans NFCS.blank172_halts_iff_nfcs_refutes

theorem blank172_nonhalting_iff_consistent_zfcm :
    ¬Halts (binaryTable% (include_str "../machines/NF_CS_172_blank.tm")) ⟨0,0,0⟩ ↔
      Entailment.Consistent 𝗭𝗙𝗖𝗠 := by
  rw [←blank172_published]
  exact NFCS.blank172_nonhalting_iff_consistent_zfcm

theorem blank172_halts_iff_zfcm_refutes :
    Halts (binaryTable% (include_str "../machines/NF_CS_172_blank.tm")) ⟨0,0,0⟩ ↔
      (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  rw [←blank172_published]
  exact NFCS.blank172_halts_iff_zfcm_refutes

#print axioms blank172
#print axioms marked171
#print axioms ten166
#print axioms nine166
#print axioms ten167
#print axioms nine167
#print axioms ten166_compact
#print axioms nine166_compact
#print axioms onHead171
#print axioms threeMarks171
#print axioms blank172_nonhalting_iff_consistent_zfcm
#print axioms blank172_halts_iff_zfcm_refutes
end NFCS.Release
