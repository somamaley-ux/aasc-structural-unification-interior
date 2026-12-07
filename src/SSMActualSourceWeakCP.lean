import SSMRawComparisonActualSource
import SSMAnonymousNeutralMarkedInventory

/-! The actual charged coefficients of the SAME constructed NeutralSource,
and its genuine reconstructed receiver, carry the weak-CP consequence of the
original live comparison. This is a forward coefficient receiving theorem;
it does not generate original source admission from successful matrices. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception

open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket AnonymousNeutral RetainedSource RawComparisonReception
open SourceQualified.Stabilizer
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def actualSourceDiracPair (x : NeutralSource a s Ω n I) : Flavor.YukawaPair I :=
  ⟨(neutralToRaw a s Ω n I x).coefficients.up,
    (neutralToRaw a s Ω n I x).coefficients.down⟩

def actualReceiverDiracPair (law : LocalLaw.LocalLawParameters)
    (r : NeutralReceiver a s Ω n I law) : Flavor.YukawaPair I :=
  let Y := receiverCoefficients a s Ω n I law (receiverRaw a s Ω n I law r)
  ⟨Y.up,Y.down⟩

theorem actual_receiver_dirac_pair_square (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    actualReceiverDiracPair a s Ω n I law (neutralPresent a s Ω n I law x) =
      actualSourceDiracPair a s Ω n I x := by
  unfold actualReceiverDiracPair
  rw [actual_neutral_raw_receiver_square,actual_coefficient_reconstruction_square]
  rfl

variable {J : Type}

theorem raw_comparison_actual_dirac_pair (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    actualSourceDiracPair a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ) =
      uniformDiracPair (originalPhases (formedArchitecture raw live)) := by
  simp [actualSourceDiracPair,sourceFromRawComparison,sourceFromAnonymousArchitecture,
    neutralToRaw,representedChargedParameters,preparedNeutralSource,uniformDiracPair,
    reexpressFamilyArrow,originalFamilyBasisOfFive,OriginalFamilyBasis.familyBasis]

theorem raw_comparison_same_source_weakCP_violation (raw : RawComparisonData J)
    (live : ¬(rawComparison raw).doubled.IsGradient) (μ : {μ : ℝ // 0 < μ}) :
    ¬YukawaWeakCP (actualSourceDiracPair a s Ω n (FormedRoot raw live)
      (sourceFromRawComparison a s Ω n raw live μ)) := by
  rw [raw_comparison_actual_dirac_pair]
  exact constraint_formed_packet_actual_weakCP_violation (formedArchitecture raw live)

theorem raw_comparison_actual_receiver_weakCP_violation (law : LocalLaw.LocalLawParameters)
    (raw : RawComparisonData J) (live : ¬(rawComparison raw).doubled.IsGradient)
    (μ : {μ : ℝ // 0 < μ}) :
    ¬YukawaWeakCP (actualReceiverDiracPair a s Ω n (FormedRoot raw live) law
      (neutralPresent a s Ω n (FormedRoot raw live) law
        (sourceFromRawComparison a s Ω n raw live μ))) := by
  rw [actual_receiver_dirac_pair_square]
  exact raw_comparison_same_source_weakCP_violation a s Ω n raw live μ

end AASCKleinGordon.StructuralSM.ActualLawReception
