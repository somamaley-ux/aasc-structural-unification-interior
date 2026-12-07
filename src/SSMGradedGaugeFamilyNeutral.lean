import SSMGradedGaugeFamilyHc
import SSMGradedGaugeNeutralFamilyHc

/-! The neutral same-L,H square under the SAME five-family substitution used
for the charged field law. Other species are present, not quotiented away. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem full_family_original_lepton (F : GenerationPacket.OriginalFamilyBasis I)
    (i : I) (a s : Fin 2) :
    fullFamilyLawMap I F (ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I i a s))=
      leptonFamilyLawMap I (F.leptonLeft : Matrix I I ℂ)
        (ChargedPolynomial.odd ChargedSM.EvenPolynomial (originalLeptonIndex I i a s)) := by
  rw [full_family_generator,lepton_family_original_generator]
  rfl

theorem full_family_lh_square (F : GenerationPacket.OriginalFamilyBasis I) (i : I) (s : Fin 2) :
    fullFamilyLawMap I F (lhOriginalElement I i s)=
      leptonFamilyLawMap I (F.leptonLeft : Matrix I I ℂ) (lhOriginalElement I i s) := by
  rw [lh_original_literal,map_sub,map_smul,map_smul,
    full_family_original_lepton,full_family_original_lepton]
  rw [map_sub,map_smul,map_smul]

theorem full_family_neutral_pair_square (F : GenerationPacket.OriginalFamilyBasis I) (i j : I) :
    fullFamilyLawMap I F (neutralOriginalPair I i j)=
      leptonFamilyLawMap I (F.leptonLeft : Matrix I I ℂ) (neutralOriginalPair I i j) := by
  simp only [neutralOriginalPair,map_sub,map_mul,full_family_lh_square]

theorem full_family_neutral_square (F : GenerationPacket.OriginalFamilyBasis I) (κ : Matrix I I ℂ) :
    fullFamilyLawMap I F (neutralWeinbergOperation I κ)=
      leptonFamilyLawMap I (F.leptonLeft : Matrix I I ℂ) (neutralWeinbergOperation I κ) := by
  simp only [neutralWeinbergOperation,map_sum,full_family_complex_smul,
    lepton_family_complex_smul,full_family_neutral_pair_square]

theorem full_original_neutral_field_family_square
    (F : GenerationPacket.OriginalFamilyBasis I) (κ : Matrix I I ℂ) :
    fullFamilyLawMap I F
      (neutralWeinbergOperation I (originalKappaRebase I F.leptonLeft κ))=
        neutralWeinbergOperation I κ := by
  rw [full_family_neutral_square,original_neutral_field_family_square]

theorem full_original_real_neutral_field_family_square
    (F : GenerationPacket.OriginalFamilyBasis I) (κ : Matrix I I ℂ) :
    fullFamilyLawMap I F
      (realNeutralWeinbergOperation I (originalKappaRebase I F.leptonLeft κ))=
        realNeutralWeinbergOperation I κ := by
  rw [realNeutralWeinbergOperation,realLawCompletion,map_add,
    ← full_family_hc_commutes,full_original_neutral_field_family_square]
  rfl

end AASCKleinGordon.StructuralSM.GradedGauge
