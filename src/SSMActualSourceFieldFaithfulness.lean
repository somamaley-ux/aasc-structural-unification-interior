import SSMActualSourceFieldLaws
import SSMGradedGaugeNeutralDetection

/-! The actual field readers reconstruct arbitrary physical Dirac coefficients
and SOURCE-SYMMETRIC neutral coefficients.  No unrestricted Weinberg injectivity
is asserted: its odd polynomial sees the symmetric part.  The same positive
law vacuum, evaluated on the same field operation, permits recovery here. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket RetainedSource GradedGauge Matrix
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

theorem actual_source_weinberg_entry_symmetric (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (i j : I) :
    sourceWeinberg a s Ω n I law x i j=sourceWeinberg a s Ω n I law x j i := by
  have h := actual_same_source_weinberg_symmetric a s Ω n I law x
  change (sourceWeinberg a s Ω n I law x)ᵀ=sourceWeinberg a s Ω n I law x at h
  exact congrArg (fun M : Matrix I I ℂ => M j i) h

theorem actual_same_source_neutral_field_probe (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (i j : I) :
    neutralMassProbe I i j (originalHiggsBackgroundEvaluation I law.higgsV
      (sourceNeutralFieldLaw a s Ω n I law x)) =
      sourceWeinberg a s Ω n I law x i j * ((law.higgsV^2/2 : ℝ) : ℂ) := by
  unfold sourceNeutralFieldLaw
  rw [neutral_weinberg_background_mass]
  apply neutral_majorana_symmetric_mass_probe
  intro k l
  rw [actual_source_weinberg_entry_symmetric a s Ω n I law x k l]

theorem actual_source_neutral_field_recovers_symmetric_weinberg
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (fields : sourceNeutralFieldLaw a s Ω n I law x=sourceNeutralFieldLaw a s Ω n I law y) :
    sourceWeinberg a s Ω n I law x=sourceWeinberg a s Ω n I law y := by
  have scale_ne : (((law.higgsV^2/2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (div_ne_zero (pow_ne_zero 2 (ne_of_gt law.higgsV_pos))
      (by norm_num : (2 : ℝ) ≠ 0))
  funext i j
  have probes := congrArg (fun field => neutralMassProbe I i j
    (originalHiggsBackgroundEvaluation I law.higgsV field)) fields
  dsimp only at probes
  rw [actual_same_source_neutral_field_probe,actual_same_source_neutral_field_probe] at probes
  apply (mul_right_injective₀ scale_ne)
  simpa only [mul_comm] using probes

theorem actual_source_neutral_field_recovers_same_mass
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (fields : sourceNeutralFieldLaw a s Ω n I law x=sourceNeutralFieldLaw a s Ω n I law y) :
    sourceNeutralMass a s Ω n I x=sourceNeutralMass a s Ω n I y := by
  rw [← actual_same_higgs_neutral_mass_receipt a s Ω n I law x,
    ← actual_same_higgs_neutral_mass_receipt a s Ω n I law y,
    actual_source_neutral_field_recovers_symmetric_weinberg a s Ω n I law x y fields]

theorem actual_source_neutral_field_recovers_same_recomputed_flow
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (fields : sourceNeutralFieldLaw a s Ω n I law x=sourceNeutralFieldLaw a s Ω n I law y)
    (L E : ℝ) : sourceNeutralFlow a s Ω n I x L E=sourceNeutralFlow a s Ω n I y L E := by
  unfold sourceNeutralFlow
  rw [actual_source_neutral_field_recovers_same_mass a s Ω n I law x y fields]

theorem actual_source_charged_field_recovers_all_complex_coefficients
    (x y : NeutralSource a s Ω n I)
    (fields : sourceChargedFieldLaw a s Ω n I x=sourceChargedFieldLaw a s Ω n I y) :
    (neutralToRaw a s Ω n I x).coefficients=(neutralToRaw a s Ω n I y).coefficients := by
  have decoded := congrArg (physicalDiracCoefficients I) fields
  simpa only [actual_charged_field_source_decoder] using decoded

end AASCKleinGordon.StructuralSM.ActualLawReception
