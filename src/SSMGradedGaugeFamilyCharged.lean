import SSMGradedGaugeFamilyProgram
import SSMGradedGaugeFamilyDirac
import SSMGradedGaugeFamilyHc

/-! Whole charged exterior-polynomial covariance under the actual five
family substitutions. Primitive rows and every component comparison are
constructed; no invariant-field or full-preservation certificate is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem full_family_up_left (F : GenerationPacket.OriginalFamilyBasis I) (i : I) (k : UpProgramIndex) :
    fullFamilyLawMap I F (upProgramLeft I i k)=
      ∑ p : I,(F.quarkLeft : Matrix I I ℂ) i p • upProgramLeft I p k := by
  rw [upProgramLeft,full_family_generator]
  rfl
theorem full_family_up_right (F : GenerationPacket.OriginalFamilyBasis I) (j : I) (k : UpProgramIndex) :
    fullFamilyLawMap I F (upProgramRight I j k)=
      ∑ q : I,entryConjugate I (F.upRight : Matrix I I ℂ) j q • upProgramRight I q k := by
  rw [upProgramRight,full_family_generator]
  apply Finset.sum_congr rfl
  intro q _
  change (GenerationPacket.dualBasisUnitary F.upRight : Matrix I I ℂ) j q • _= _
  rw [dual_basis_unitary_entry]
  rfl
theorem full_family_down_left (F : GenerationPacket.OriginalFamilyBasis I) (i : I) (k : DownProgramIndex) :
    fullFamilyLawMap I F (downProgramLeft I i k)=
      ∑ p : I,(F.quarkLeft : Matrix I I ℂ) i p • downProgramLeft I p k := by
  rw [downProgramLeft,full_family_generator]
  rfl
theorem full_family_down_right (F : GenerationPacket.OriginalFamilyBasis I) (j : I) (k : DownProgramIndex) :
    fullFamilyLawMap I F (downProgramRight I j k)=
      ∑ q : I,entryConjugate I (F.downRight : Matrix I I ℂ) j q • downProgramRight I q k := by
  rw [downProgramRight,full_family_generator]
  apply Finset.sum_congr rfl
  intro q _
  change (GenerationPacket.dualBasisUnitary F.downRight : Matrix I I ℂ) j q • _= _
  rw [dual_basis_unitary_entry]
  rfl
theorem full_family_lepton_left (F : GenerationPacket.OriginalFamilyBasis I) (i : I) (k : LeptonProgramIndex) :
    fullFamilyLawMap I F (leptonProgramLeft I i k)=
      ∑ p : I,(F.leptonLeft : Matrix I I ℂ) i p • leptonProgramLeft I p k := by
  rw [leptonProgramLeft,full_family_generator]
  rfl
theorem full_family_lepton_right (F : GenerationPacket.OriginalFamilyBasis I) (j : I) (k : LeptonProgramIndex) :
    fullFamilyLawMap I F (leptonProgramRight I j k)=
      ∑ q : I,entryConjugate I (F.chargedRight : Matrix I I ℂ) j q • leptonProgramRight I q k := by
  rw [leptonProgramRight,full_family_generator]
  apply Finset.sum_congr rfl
  intro q _
  change (GenerationPacket.dualBasisUnitary F.chargedRight : Matrix I I ℂ) j q • _= _
  rw [dual_basis_unitary_entry]
  rfl

theorem full_family_charged_polynomial_transform (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) :
    fullFamilyLawMap I F (ChargedSM.chargedOperation I Y)=
      ChargedSM.chargedOperation I (chiralFamilyTransform I F Y) := by
  rw [← charged_family_program_square,← charged_family_program_square]
  unfold chargedFamilyProgram
  rw [map_add,map_add]
  have hu := family_program_map I (fullFamilyLawMap I F)
    (F.quarkLeft : Matrix I I ℂ) Y.up (entryConjugate I (F.upRight : Matrix I I ℂ))
    (upProgramCoefficient I) (upProgramLeft I) (upProgramRight I)
    (fun k => by simp only [upProgramCoefficient,full_family_complex_smul,AlgHom.commutes])
    (full_family_up_left I F) (full_family_up_right I F)
  have hd := family_program_map I (fullFamilyLawMap I F)
    (F.quarkLeft : Matrix I I ℂ) Y.down (entryConjugate I (F.downRight : Matrix I I ℂ))
    (downProgramCoefficient I) (downProgramLeft I) (downProgramRight I)
    (fun k => by simp only [downProgramCoefficient,full_family_complex_smul,AlgHom.commutes])
    (full_family_down_left I F) (full_family_down_right I F)
  have he := family_program_map I (fullFamilyLawMap I F)
    (F.leptonLeft : Matrix I I ℂ) Y.chargedLepton (entryConjugate I (F.chargedRight : Matrix I I ℂ))
    (leptonProgramCoefficient I) (leptonProgramLeft I) (leptonProgramRight I)
    (fun k => by simp only [leptonProgramCoefficient,full_family_complex_smul,AlgHom.commutes])
    (full_family_lepton_left I F) (full_family_lepton_right I F)
  rw [hu,hd,he]
  rfl

theorem physical_charged_field_family_square (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) :
    fullFamilyLawMap I F (physicalChargedLaw I (physicalDiracFamilyRebase I F Y))=
      physicalChargedLaw I Y := by
  unfold physicalChargedLaw realChargedOperation realLawCompletion
  rw [map_add,← full_family_hc_commutes,full_family_charged_polynomial_transform,
    physical_dirac_chiral_family_square]

end AASCKleinGordon.StructuralSM.GradedGauge
