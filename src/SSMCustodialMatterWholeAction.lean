import SSMCustodialMatterEvenAlgebra
import SSMCustodialMatterOddProfile
import SSMGradedGaugePhysicalHc

/-! Constructed custodial action on the ENTIRE same old charged law algebra,
with actual h.c. commutation. This constructs the action before deciding
whether a numerical Yukawa law is fixed by it. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open CustodialScalar GradedGauge
universe u
variable (I : Type u) [Fintype I]

def oddRightFree : SU2 →*
    ((OddIndex I →₀ ℂ) ≃ₗ[ℂ] (OddIndex I →₀ ℂ)) :=
  freeCoordinateDualRepresentation (OddIndex I) (oddRightHom I)

theorem actual_odd_free_hc_square (R : SU2) (x : OddIndex I →₀ ℂ) :
    conjugateFreeSwap (oddConjugateIndex I) (oddRightFree I R x)=
      oddRightFree I R (conjugateFreeSwap (oddConjugateIndex I) x) := by
  classical
  exact conjugate_free_dual_commutes (oddRightHom I) (oddConjugateIndex I)
    (oddConjugateIndex_involutive I) (actual_odd_profile_hc_square I) R x

def wholeTensorRight : SU2 →*
    (ChargedTensorAlgebra I ≃ₐ[ℂ] ChargedTensorAlgebra I) :=
  wholeAlgebraAction
    (freeCoordinateDualRepresentation ChargedSM.EvenIndex evenRightProfileHom)
    (oddRightFree I)

theorem actual_whole_tensor_right_hc_square (R : SU2) (x : ChargedTensorAlgebra I) :
    actualTensorHc I (wholeTensorRight I R x)=
      wholeTensorRight I R (actualTensorHc I x) := by
  apply tensor_hc_aut_commutes
  · exact actual_even_free_hc_square R
  · exact actual_odd_free_hc_square I R

def wholeRetainedRight : SU2 →*
    (ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I) :=
  transportAlgebraAction (wholeTensorRight I) (chargedTensorEquiv I)

theorem actual_whole_retained_right_square (R : SU2) (x : ChargedSM.LawAlgebra I) :
    chargedTensorEquiv I (wholeRetainedRight I R x)=
      wholeTensorRight I R (chargedTensorEquiv I x) :=
  transport_algebra_action_square (wholeTensorRight I) (chargedTensorEquiv I) R x

theorem actual_whole_retained_right_hc_square (R : SU2) (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (wholeRetainedRight I R x)=
      wholeRetainedRight I R (actualRetainedHc I x) := by
  apply (chargedTensorEquiv I).injective
  rw [actual_retained_hc_square,actual_whole_retained_right_square,
    actual_whole_tensor_right_hc_square,actual_whole_retained_right_square,
    actual_retained_hc_square]

end AASCKleinGordon.StructuralSM.CustodialMatter
