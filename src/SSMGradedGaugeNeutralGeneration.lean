import SSMGradedGaugeNeutralDetection
import SSMGenerationUniformJointReceipt

/-! Actual field-polynomial reception of the frozen common-v neutral source
packet. The matrix factor alone is not called a field receiver: the preceding
modules construct and identify its same-field polynomial and mass evaluation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped ComplexOrder MatrixOrder
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def generatedNeutralFieldOperation (μ v : ℝ) : ChargedSM.LawAlgebra I :=
  neutralWeinbergOperation I (GenerationPacket.neutralWeinbergTensor μ v)

theorem generated_neutral_field_gauge_invariant (μ v : ℝ) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (generatedNeutralFieldOperation I μ v)=
      generatedNeutralFieldOperation I μ v :=
  actual_neutral_weinberg_invariant I _ g

theorem generated_neutral_field_background_mass (μ v : ℝ) (hv : v≠0) :
    originalHiggsBackgroundEvaluation I v (generatedNeutralFieldOperation I μ v)=
      neutralMajoranaMassOperation I (GenerationPacket.neutralMajoranaMass μ) := by
  unfold generatedNeutralFieldOperation
  rw [neutral_weinberg_background_mass]
  apply congrArg (neutralMajoranaMassOperation I)
  funext i j
  have h := congrArg (fun M : Matrix I I ℂ => M i j)
    (GenerationPacket.neutralWeinbergTensor_mass_receipt (I:=I) μ v hv)
  simpa [Matrix.smul_apply,smul_eq_mul,mul_comm,Complex.ofReal_div,Complex.ofReal_pow] using h

theorem generated_neutral_mass_symmetric (μ : ℝ) (i j : I) :
    GenerationPacket.neutralMajoranaMass μ i j=GenerationPacket.neutralMajoranaMass μ j i := by
  have h : (GenerationPacket.neutralMajoranaMass (I:=I) μ).IsSymm :=
    (GenerationPacket.neutralMajoranaFactor_symmetric (I:=I)).smul _
  exact (congrArg (fun M : Matrix I I ℂ => M i j) h).symm

theorem generated_neutral_mass_ne_zero [Nonempty I] (μ : ℝ) (hμ : μ≠0) :
    GenerationPacket.neutralMajoranaMass (I:=I) μ≠0 := by
  have hN : GenerationPacket.neutralResponse (I:=I)≠0 :=
    (GenerationPacket.neutralResponse_posDef (I:=I)).isUnit.ne_zero
  have hn := smul_ne_zero (pow_ne_zero 2 hμ) hN
  intro hm
  apply hn
  rw [← GenerationPacket.neutralMajoranaMass_response μ,hm,zero_mul]

theorem generated_neutral_mass_polynomial_ne_zero [Nonempty I] (μ : ℝ) (hμ : μ≠0) :
    neutralMajoranaMassOperation I (GenerationPacket.neutralMajoranaMass μ)≠0 := by
  classical
  have hm := generated_neutral_mass_ne_zero I μ hμ
  obtain ⟨i,j,hij⟩ : ∃ i j,GenerationPacket.neutralMajoranaMass μ i j≠0 := by
    by_contra h
    push_neg at h
    apply hm
    ext i j
    exact h i j
  exact neutral_majorana_mass_operation_ne_zero I _ (generated_neutral_mass_symmetric I μ) i j hij

theorem generated_neutral_field_polynomial_ne_zero [Nonempty I]
    (μ v : ℝ) (hμ : μ≠0) (hv : v≠0) :
    generatedNeutralFieldOperation I μ v≠0 := by
  intro hz
  have h := generated_neutral_field_background_mass I μ v hv
  rw [hz,map_zero] at h
  exact generated_neutral_mass_polynomial_ne_zero I μ hμ h.symm

end AASCKleinGordon.StructuralSM.GradedGauge
