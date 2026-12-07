import SSMCustodialMatterWholeAction
import SSMCustodialMatterAlignedScalar

/-! Full exterior-polynomial and actual h.c. consequence of the computed
aligned coefficient identity. Alignment and absent unmatched lepton Yukawa
are original branch conditions, never empirical conclusions or licenses. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open CustodialScalar GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem actual_aligned_tensor_law_invariant (Y : I → I → ℂ) (R : SU2) :
    wholeTensorRight I R
      (chargedTensorEquiv I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)))=
        chargedTensorEquiv I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)) := by
  have h := graded_tensor_invariant evenRightProfileHom (oddRightHom I) R
    (chargedCoefficientTensor I (alignedMinimalYukawa I Y)) (fun H x y => by
      rw [charged_coefficient_scalar_identity,charged_coefficient_scalar_identity,
        actual_family_component_formula,actual_family_component_formula]
      exact actual_original_aligned_scalar_invariant I Y R⁻¹ H x y)
  calc
    wholeTensorRight I R
        (chargedTensorEquiv I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)))=
      wholeTensorRight I R
        (finiteTensorImage gradedMonomialTrilinear
          (chargedCoefficientTensor I (alignedMinimalYukawa I Y))) :=
      congrArg (wholeTensorRight I R) (charged_tensor_image_square I _).symm
    _=finiteTensorImage gradedMonomialTrilinear
        (chargedCoefficientTensor I (alignedMinimalYukawa I Y)) := h
    _=chargedTensorEquiv I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)) :=
      charged_tensor_image_square I _

theorem actual_aligned_original_polynomial_invariant (Y : I → I → ℂ) (R : SU2) :
    wholeRetainedRight I R (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y))=
      ChargedSM.chargedOperation I (alignedMinimalYukawa I Y) := by
  apply (chargedTensorEquiv I).injective
  rw [actual_whole_retained_right_square,actual_aligned_tensor_law_invariant]

theorem actual_aligned_original_plus_hc_invariant (Y : I → I → ℂ) (R : SU2) :
    wholeRetainedRight I R
      (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)+
        actualRetainedHc I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)))=
      ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)+
        actualRetainedHc I (ChargedSM.chargedOperation I (alignedMinimalYukawa I Y)) := by
  rw [map_add,← actual_whole_retained_right_hc_square,
    actual_aligned_original_polynomial_invariant]

theorem actual_received_MIN_polynomial_branch
    (Y : ChargedSM.YukawaParameters I) (halign : Y.up=Y.down)
    (hlepton : Y.chargedLepton=0) (R : SU2) :
    wholeRetainedRight I R (ChargedSM.chargedOperation I Y)=
      ChargedSM.chargedOperation I Y := by
  have hY : Y=alignedMinimalYukawa I Y.up := by
    cases Y
    cases halign
    cases hlepton
    rfl
  rw [hY]
  exact actual_aligned_original_polynomial_invariant I _ R

end AASCKleinGordon.StructuralSM.CustodialMatter
