import SSMCustodialMatterConnectionCommutation
import SSMFermionJetLocalPolynomial

/-! The transformed connection in the actual whole kinetic polynomial is
literally the same reduced formed connection. No commutant premise is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix LocalLaw CustodialScalar GradedGauge PhysicalOperative
universe u
variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq _

theorem actual_phase_zero_matrix_commutes (R : SU2)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p) (mu : Fin 4) :
    fermionFormedConnection I p (phaseZeroConnection p A) mu * internalRightMatrix I R=
      internalRightMatrix I R * fermionFormedConnection I p (phaseZeroConnection p A) mu := by
  classical
  ext a b
  have h := actual_phase_zero_internal_connection_square I R p A mu (Pi.single b 1)
  simp_rw [← actual_internal_matrix_action] at h
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at h
  have e := congrFun h a
  simpa only [Matrix.mulVec_single_one] using e

theorem actual_right_internal_star_inverse (R : SU2) :
    (internalRightMatrix I R).conjTranspose * internalRightMatrix I R=1 :=
  Matrix.mem_unitaryGroup_iff'.mp (actual_internal_matrix_unitary I R)

theorem actual_right_internal_inverse_star (R : SU2) :
    internalRightMatrix I R * (internalRightMatrix I R).conjTranspose=1 :=
  Matrix.mem_unitaryGroup_iff.mp (actual_internal_matrix_unitary I R)

theorem actual_phase_zero_transformed_potential (R : SU2)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p) (mu : Fin 4) :
    fermionTransformedPotential (internalRightMatrix I R)
        (internalRightMatrix I R).conjTranspose 0
        (fermionFormedConnection I p (phaseZeroConnection p A) mu)=
      fermionFormedConnection I p (phaseZeroConnection p A) mu := by
  unfold fermionTransformedPotential
  rw [Matrix.zero_mul,smul_zero,sub_zero,← actual_phase_zero_matrix_commutes,
    Matrix.mul_assoc,actual_right_internal_inverse_star,Matrix.mul_one]

end AASCKleinGordon.StructuralSM.CustodialMatter
