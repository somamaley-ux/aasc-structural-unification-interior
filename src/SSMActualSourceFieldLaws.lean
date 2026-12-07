import SSMActualSourceWeakCP
import SSMGradedGaugeDiracConvention
import SSMGradedGaugeNeutralGeneration

/-! Actual charged and neutral same-field laws read from ONE NeutralSource.
The physical Dirac convention is decoded, not silently transposed. The same
source kappa and the SAME law vacuum supply the actual neutral background
mass. These operation witnesses do not stand in for original P0/mediation. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket AnonymousNeutral RetainedSource RawComparisonReception
open GradedGauge SourceQualified.Stabilizer Matrix
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sourceChargedFieldLaw (x : NeutralSource a s Ω n I) : ChargedSM.LawAlgebra I :=
  physicalChargedLaw I (neutralToRaw a s Ω n I x).coefficients

def sourceNeutralFieldLaw (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : ChargedSM.LawAlgebra I :=
  neutralWeinbergOperation I (sourceWeinberg a s Ω n I law x)

theorem actual_charged_field_source_decoder (x : NeutralSource a s Ω n I) :
    physicalDiracCoefficients I (sourceChargedFieldLaw a s Ω n I x) =
      (neutralToRaw a s Ω n I x).coefficients :=
  physical_dirac_coefficients_recover I _

theorem actual_charged_field_source_gauge_invariant (x : NeutralSource a s Ω n I)
    (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (sourceChargedFieldLaw a s Ω n I x) =
      sourceChargedFieldLaw a s Ω n I x :=
  physical_charged_law_gauge_invariant I _ g

theorem actual_charged_field_source_self_conjugate (x : NeutralSource a s Ω n I) :
    actualRetainedHc I (sourceChargedFieldLaw a s Ω n I x) = sourceChargedFieldLaw a s Ω n I x :=
  physical_charged_law_self_conjugate I _

theorem actual_neutral_field_source_gauge_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (sourceNeutralFieldLaw a s Ω n I law x) =
      sourceNeutralFieldLaw a s Ω n I law x :=
  actual_neutral_weinberg_invariant I _ g

theorem actual_neutral_field_same_higgs_background_mass (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    originalHiggsBackgroundEvaluation I law.higgsV (sourceNeutralFieldLaw a s Ω n I law x) =
      neutralMajoranaMassOperation I (sourceNeutralMass a s Ω n I x) := by
  unfold sourceNeutralFieldLaw
  rw [neutral_weinberg_background_mass]
  apply congrArg (neutralMajoranaMassOperation I)
  funext i j
  have receipt := congrArg (fun M : Matrix I I ℂ => M i j)
    (actual_same_higgs_neutral_mass_receipt a s Ω n I law x)
  simpa [Matrix.smul_apply,smul_eq_mul,mul_comm,Complex.ofReal_div,Complex.ofReal_pow] using receipt

def decodedFieldDiracPair (x : NeutralSource a s Ω n I) : Flavor.YukawaPair I :=
  let Y := physicalDiracCoefficients I (sourceChargedFieldLaw a s Ω n I x)
  ⟨Y.up,Y.down⟩

theorem actual_field_dirac_pair_square (x : NeutralSource a s Ω n I) :
    decodedFieldDiracPair a s Ω n I x=actualSourceDiracPair a s Ω n I x := by
  unfold decodedFieldDiracPair
  rw [actual_charged_field_source_decoder]
  rfl

def zeroDiracCoefficients : ChargedSM.YukawaParameters I := ⟨0,0,0⟩

omit [Fintype I] [DecidableEq I] in
theorem physical_dirac_decoder_zero :
    physicalDiracCoefficients I (0 : ChargedSM.LawAlgebra I)=zeroDiracCoefficients I := by
  apply dirac_yukawa_parameters_ext
  all_goals
    funext i j
    simp [physicalDiracCoefficients,zeroDiracCoefficients,ChargedSM.upProbe,
      ChargedSM.downProbe,ChargedSM.leptonProbe,ChargedPolynomial.readOddPair]

variable {J : Type}

theorem raw_same_source_physical_field_weakCP_violation (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    ¬YukawaWeakCP (decodedFieldDiracPair a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ)) := by
  rw [actual_field_dirac_pair_square]
  exact raw_comparison_same_source_weakCP_violation a s Ω n raw live μ

theorem raw_same_source_charged_field_nonzero (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    sourceChargedFieldLaw a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ) ≠ 0 := by
  intro zero
  have decoded := actual_charged_field_source_decoder a s Ω n (FormedRoot raw live)
    (sourceFromRawComparison a s Ω n raw live μ)
  rw [zero,physical_dirac_decoder_zero] at decoded
  have upZero := (congrArg ChargedSM.YukawaParameters.up decoded).symm
  change (actualSourceDiracPair a s Ω n (FormedRoot raw live)
    (sourceFromRawComparison a s Ω n raw live μ)).up=0 at upZero
  rw [raw_comparison_actual_dirac_pair] at upZero
  change (upYukawa (I:=FormedRoot raw live))=0 at upZero
  have inhabited : Nonempty (FormedRoot raw live) := Fintype.card_pos_iff.mp (by
    rw [formed_root_count_is_output];decide)
  obtain ⟨i⟩ := inhabited
  have entry := congrArg (fun M : Matrix (FormedRoot raw live) (FormedRoot raw live) ℂ => M i i) upZero
  have realZero : occurrenceNumber i=0 := by simpa [upYukawa] using entry
  have lower := occurrenceNumber_one_le i
  linarith

theorem raw_same_source_neutral_field_receipt (law : LocalLaw.LocalLawParameters)
    (raw : RawComparisonData J) (live : ¬(rawComparison raw).doubled.IsGradient)
    (μ : {μ : ℝ // 0 < μ}) :
    sourceNeutralFieldLaw a s Ω n (FormedRoot raw live) law
      (sourceFromRawComparison a s Ω n raw live μ) =
      generatedNeutralFieldOperation (FormedRoot raw live) μ.val law.higgsV := by
  simp [sourceNeutralFieldLaw,sourceWeinberg,sourceFromRawComparison,sourceFromAnonymousArchitecture,
    preparedNeutralSource,transformedWeinbergTensor,reexpressFamilyArrow,
    originalFamilyBasisOfFive,OriginalFamilyBasis.familyBasis,dualBasisUnitary,
    generatedNeutralFieldOperation]

theorem raw_same_source_neutral_field_nonzero (law : LocalLaw.LocalLawParameters)
    (raw : RawComparisonData J) (live : ¬(rawComparison raw).doubled.IsGradient)
    (μ : {μ : ℝ // 0 < μ}) :
    sourceNeutralFieldLaw a s Ω n (FormedRoot raw live) law
      (sourceFromRawComparison a s Ω n raw live μ) ≠ 0 := by
  letI : Nonempty (FormedRoot raw live) := Fintype.card_pos_iff.mp (by
    rw [formed_root_count_is_output];decide)
  rw [raw_same_source_neutral_field_receipt]
  exact generated_neutral_field_polynomial_ne_zero _ μ.val law.higgsV
    (ne_of_gt μ.property) (ne_of_gt law.higgsV_pos)

end AASCKleinGordon.StructuralSM.ActualLawReception
