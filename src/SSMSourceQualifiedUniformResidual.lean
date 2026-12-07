import SSMSourceQualifiedWeinbergStabilizer
import SSMSourceQualifiedResidualGroup

/-! An occupied, all-finite/all-phase classical coefficient residual group.
Only the actual family parameters and their original positivity/nonzero domain
are received. The stabilizer and its group isomorphism are proof outputs.
Reception through original gauge/anomaly/theta and full-source attachments
remains a separate gate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def uniform_weinberg_residual_group (z : EdgePhases I) (μ v : ℝ)
    (positiveMass : 0 < μ) (nonzeroVacuum : v ≠ 0) :
    unitary ℂ × involutivePhases ≃*
      MulAction.stabilizer (FiveUnitaryCoefficientGroup I) (uniformWeinbergPacket z μ v) :=
  MulEquiv.ofBijective (residualIntoStabilizer (uniformWeinbergPacket z μ v)) ⟨by
    intro r s same
    exact fiveResidualEmbedding_injective (congrArg Subtype.val same), by
    intro g
    obtain ⟨q, l, same, hs⟩ :=
      (uniform_weinberg_five_unitary_stabilizer z μ v positiveMass nonzeroVacuum g.val).mp g.property
    exact ⟨(q, ⟨l, hs⟩), Subtype.ext same.symm⟩⟩

omit [Nonempty I] in
theorem uniform_residual_action_retains_five_operands (z : EdgePhases I) (μ v : ℝ)
    (r : unitary ℂ × involutivePhases) :
    fiveResidualEmbedding (I := I) r • uniformWeinbergPacket z μ v = uniformWeinbergPacket z μ v :=
  every_residual_element_fixes_packet _ r

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
