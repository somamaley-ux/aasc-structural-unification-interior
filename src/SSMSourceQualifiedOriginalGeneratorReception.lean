import SSMSourceQualifiedPhaseReadoutReception
import SSMSourceQualifiedNeutralFlowReception

/-! Every actual original family generator is received from four literal
coefficient-arrow equations for ONE five-unitary arrow and ONE fixed parameter
packet. Projector, pair/triangle and propagation compatibility are conclusions.
No all-generator/whole-use compatibility certificate is supplied.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open Matrix
open AASCKleinGordon.StructuralSM GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_coefficient_arrows_receive_every_original_generator
    (z w : EdgePhases I) (p : OriginalFamilyParameters) (F G H : OriginalFamilyBasis I)
    (up : reexpressFamilyArrow H.familyBasis .upRight .quarkLeft
      (reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (down : reexpressFamilyArrow H.familyBasis .downRight .quarkLeft
      (reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z)) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w))
    (charged : reexpressFamilyArrow H.familyBasis .chargedRight .leptonLeft
      (reexpressFamilyArrow F.familyBasis .chargedRight .leptonLeft leptonYukawa) =
      reexpressFamilyArrow G.familyBasis .chargedRight .leptonLeft leptonYukawa)
    (weinberg : reexpressFamilyArrow H.familyBasis .leptonLeft .leptonDual
      (transformedWeinbergTensor F p.massScale p.vacuum) =
      transformedWeinbergTensor G p.massScale p.vacuum)
    (g : OriginalFamilyGenerator I) :
    reexpressFamilyResult H.familyBasis
      (evalOriginalFamilyUseInBasis z p F.familyBasis (.generator g)) =
      evalOriginalFamilyUseInBasis w p G.familyBasis (.generator g) := by
  cases g with
  | up =>
    change Except.ok (FamilyValue.arrow .upRight .quarkLeft
      (reexpressFamilyArrow H.familyBasis .upRight .quarkLeft
        (reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa))) = _
    rw [up]
    rfl
  | down =>
    change Except.ok (FamilyValue.arrow .downRight .quarkLeft
      (reexpressFamilyArrow H.familyBasis .downRight .quarkLeft
        (reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z)))) = _
    rw [down]
    rfl
  | chargedLepton =>
    change Except.ok (FamilyValue.arrow .chargedRight .leptonLeft
      (reexpressFamilyArrow H.familyBasis .chargedRight .leptonLeft
        (reexpressFamilyArrow F.familyBasis .chargedRight .leptonLeft leptonYukawa))) = _
    rw [charged]
    rfl
  | weinberg =>
    rw [original_generator_weinberg_receiving_square z p F,
      original_generator_weinberg_receiving_square w p G]
    change Except.ok (FamilyValue.arrow .leptonLeft .leptonDual
      (reexpressFamilyArrow H.familyBasis .leptonLeft .leptonDual
        (transformedWeinbergTensor F p.massScale p.vacuum))) = _
    rw [weinberg]
  | quarkProjection root =>
    change Except.ok (FamilyValue.arrow .quarkLeft .quarkLeft
      (Flavor.conjugate H.quarkLeft
        (reexpressFamilyArrow F.familyBasis .quarkLeft .quarkLeft root.projector))) = _
    rw [actual_up_arrow_transports_original_quark_root F G H.quarkLeft H.upRight up root]
    rfl
  | leptonProjection endpoint =>
    change Except.ok (FamilyValue.arrow .leptonLeft .leptonLeft
      (Flavor.conjugate H.leptonLeft
        (reexpressFamilyArrow F.familyBasis .leptonLeft .leptonLeft endpoint.projector))) = _
    rw [actual_lepton_arrow_transports_original_endpoint F G H.leptonLeft H.chargedRight charged endpoint]
    rfl
  | propagation L E =>
    by_cases energy : 0 < E
    · rw [original_generator_propagation_receiving_square z p F L E energy,
        original_generator_propagation_receiving_square w p G L E energy]
      change Except.ok (FamilyValue.arrow .leptonLeft .leptonLeft
        (Flavor.conjugate H.leptonLeft
          (neutralMassSourceFlow (transformedNeutralMass F p.massScale) L E))) = _
      rw [actual_original_weinberg_arrow_transports_propagation F G H.leptonLeft
        (dualBasisUnitary H.leptonLeft) p.massScale p.vacuum (ne_of_gt p.vacuum_pos) weinberg L E]
    · simp [evalOriginalFamilyUseInBasis, originalUseFamily, originalGeneratorFamily,
        evalFamilyUseInBasis, evalFamilyGenerator, p.massScale_pos, energy, reexpressFamilyResult]
  | pair i j =>
    change Except.ok (FamilyValue.scalar
      ((lineProjector i * uniformChargedResponse z * lineProjector j * uniformChargedResponse z).trace)) = _
    rw [actual_up_down_arrows_force_pair_readout z w F G H.quarkLeft H.upRight H.downRight up down i j]
    rfl
  | triangle i j k =>
    change Except.ok (FamilyValue.scalar
      ((lineProjector i * uniformChargedResponse z * lineProjector j * uniformChargedResponse z *
        lineProjector k * uniformChargedResponse z).trace)) = _
    rw [actual_up_down_arrows_force_triangle_readout z w F G H.quarkLeft H.upRight H.downRight up down i j k]
    rfl

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
