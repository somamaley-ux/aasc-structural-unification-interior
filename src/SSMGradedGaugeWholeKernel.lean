import SSMGradedGaugeCentralReceiver

/-! Exact whole graded kernel for the nonempty received family branch.
The quotient action is a constructed whole-algebra action, not just six
carrier actions or a charge-sum test. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge
universe u
variable (I : Type u) [Fintype I]

theorem retained_identity_forces_tensor_identity (g : SMGroup)
    (h : actualRetainedLawAction I g=1) : actualGradedAction I g=1 := by
  apply AlgEquiv.ext
  intro x
  have hh := congrArg (fun F : ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I =>
    chargedTensorEquiv I (F ((chargedTensorEquiv I).symm x))) h
  change chargedTensorEquiv I (actualRetainedLawAction I g ((chargedTensorEquiv I).symm x))=
    chargedTensorEquiv I ((chargedTensorEquiv I).symm x) at hh
  rw [actual_retained_law_action_square] at hh
  simpa using hh

theorem actual_retained_action_kernel_iff [Nonempty I] (g : SMGroup) :
    actualRetainedLawAction I g=1 ↔ g∈smCommonKernel := by
  classical
  constructor
  · intro h
    have ht := retained_identity_forces_tensor_identity I g h
    have ho := whole_tensor_identity_forces_odd ChargedSM.EvenIndex (OddIndex I)
      (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g)
      (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g) ht
    have hp := (free_coordinate_dual_identity_iff (OddIndex I) (physicalOddRepresentation I) g).mp ho
    exact physical_odd_identity_forces_common_kernel I g hp
  · intro hg
    have hq : (QuotientGroup.mk g : SMGroup ⧸ smCommonKernel)=1 :=
      (QuotientGroup.eq_one_iff g).mpr hg
    rw [← quotient_retained_action_square,hq,map_one]

theorem actual_retained_action_kernel [Nonempty I] :
    (actualRetainedLawAction I).ker=smCommonKernel := by
  ext g
  exact actual_retained_action_kernel_iff I g

theorem quotient_retained_action_kernel_trivial [Nonempty I]
    (x : SMGroup ⧸ smCommonKernel) (hx : quotientRetainedLawAction I x=1) : x=1 := by
  revert hx
  refine QuotientGroup.induction_on x ?_
  intro g hx
  rw [quotient_retained_action_square] at hx
  exact (QuotientGroup.eq_one_iff g).mpr ((actual_retained_action_kernel_iff I g).mp hx)

theorem quotient_retained_action_injective [Nonempty I] :
    Function.Injective (quotientRetainedLawAction I) := by
  intro x y hxy
  apply mul_inv_eq_one.mp
  apply quotient_retained_action_kernel_trivial I
  rw [map_mul,map_inv,hxy,mul_inv_cancel]

def chosenCentralRetainedLawAction (N : Subgroup SMGroup) [N.Normal]
    (hN : N≤smCommonKernel) :
    (SMGroup ⧸ N) →* (ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I) :=
  QuotientGroup.lift N (actualRetainedLawAction I) (fun g hg => by
    change actualRetainedLawAction I g=1
    have hq : (QuotientGroup.mk g : SMGroup ⧸ smCommonKernel)=1 :=
      (QuotientGroup.eq_one_iff g).mpr (hN hg)
    rw [← quotient_retained_action_square,hq,map_one])

theorem chosen_central_retained_action_square (N : Subgroup SMGroup) [N.Normal]
    (hN : N≤smCommonKernel) (g : SMGroup) :
    chosenCentralRetainedLawAction I N hN (QuotientGroup.mk g)=actualRetainedLawAction I g := rfl

end AASCKleinGordon.StructuralSM.GradedGauge
