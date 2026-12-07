import SSMSourceQualifiedNeutralLedgerReflection
import SSMSourceQualifiedFiveFamilyTraceClassification

/-! The actual enriched source coefficient packet, formed before any stratum.
It uses the same Higgs vacuum and linked symmetric Weinberg tensor. The
complete neutral receiver reflects this packet by its actual charged-operator
decoder and Weinberg readout; it does not expose arbitrary raw basis matrices.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASC.KernelReference
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket RetainedSource Stabilizer
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def actualNeutralCoefficientPacket (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : ChargedNeutralPacket I :=
  ⟨⟨(representedChargedParameters a s Ω n I x).up,
      (representedChargedParameters a s Ω n I x).down⟩,
    ⟨⟨(representedChargedParameters a s Ω n I x).chargedLepton,sourceWeinberg a s Ω n I law x⟩,
      actual_same_source_weinberg_symmetric a s Ω n I law x⟩⟩

theorem actual_neutral_packet_basis_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I) :
    actualNeutralCoefficientPacket a s Ω n I law (changeNeutralBasis a s Ω n I g x) =
      g • actualNeutralCoefficientPacket a s Ω n I law x := by
  have charged := actual_changed_source_charged_squares a s Ω n I g x
  have neutral := actual_changed_source_weinberg_square a s Ω n I law g x
  apply ChargedNeutralPacket.ext
  · change Flavor.YukawaPair.mk _ _ = Flavor.YukawaPair.mk _ _
    congr 1
    · exact charged.1
    · exact charged.2.1
  · apply Subtype.ext
    apply MajoranaPair.ext
    · exact charged.2.2
    · exact neutral

theorem actual_neutral_receiver_equality_reflects_coefficient_packet
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (same : neutralPresent a s Ω n I law x = neutralPresent a s Ω n I law y) :
    actualNeutralCoefficientPacket a s Ω n I law x = actualNeutralCoefficientPacket a s Ω n I law y := by
  have charged := congrArg (fun r => receiverCoefficients a s Ω n I law (receiverRaw a s Ω n I law r)) same
  change representedChargedParameters a s Ω n I x = representedChargedParameters a s Ω n I y at charged
  have neutral := congrArg (receiverWeinberg a s Ω n I law) same
  apply ChargedNeutralPacket.ext
  · change Flavor.YukawaPair.mk _ _ = Flavor.YukawaPair.mk _ _
    congr 1
    · exact congrArg ChargedSM.YukawaParameters.up charged
    · exact congrArg ChargedSM.YukawaParameters.down charged
  · apply Subtype.ext
    apply MajoranaPair.ext
    · exact congrArg ChargedSM.YukawaParameters.chargedLepton charged
    · exact neutral

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
