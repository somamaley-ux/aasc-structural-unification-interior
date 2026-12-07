import SSMCustodialMatterCompletedDetectors
import SSMGradedGaugeFamilyCharged
import SSMGradedGaugeFamilyEquiv

/-! Actual constant family change on the ENTIRE retained original polynomial
and h.c. Conjugation constructs a custodial action before its fixed laws are
classified. This zeroth-law leaf does not assert kinetic or physical reception. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge CustodialMatter CustodialScalar
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def familyLawEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I :=
  (fullFamilyLawEquiv I F).restrictScalars ℂ

def completedYukawa (Y : ChargedSM.YukawaParameters I) : ChargedSM.LawAlgebra I :=
  ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y)

theorem actual_family_completed_square (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) :
    familyLawEquiv I F (completedYukawa I Y)=
      completedYukawa I (chiralFamilyTransform I F Y) := by
  change fullFamilyLawMap I F (_+_)=_
  rw [full_family_real_completion,full_family_charged_polynomial_transform]
  rfl

def familyCustodialAction (F : GenerationPacket.OriginalFamilyBasis I) (R : SU2) :
    ChargedSM.LawAlgebra I ≃ₐ[ℂ] ChargedSM.LawAlgebra I :=
  (familyLawEquiv I F).trans ((wholeRetainedRight I R).trans (familyLawEquiv I F).symm)

theorem actual_family_action_square (F : GenerationPacket.OriginalFamilyBasis I)
    (R : SU2) (x : ChargedSM.LawAlgebra I) :
    familyLawEquiv I F (familyCustodialAction I F R x)=
      wholeRetainedRight I R (familyLawEquiv I F x) := by
  exact (familyLawEquiv I F).apply_symm_apply _

theorem actual_family_action_identity (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) : familyCustodialAction I F 1 x=x := by
  apply (familyLawEquiv I F).injective
  rw [actual_family_action_square]
  simp

theorem actual_family_action_composition (F : GenerationPacket.OriginalFamilyBasis I)
    (R S : SU2) (x : ChargedSM.LawAlgebra I) :
    familyCustodialAction I F (R*S) x=
      familyCustodialAction I F R (familyCustodialAction I F S x) := by
  apply (familyLawEquiv I F).injective
  simp only [actual_family_action_square,map_mul]
  rfl

theorem actual_family_fixed_law_iff (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,familyCustodialAction I F R (completedYukawa I Y)=completedYukawa I Y) ↔
      (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down ∧
        (chiralFamilyTransform I F Y).chargedLepton=0 := by
  rw [← actual_MIN_completed_polynomial_invariance_iff I (chiralFamilyTransform I F Y)]
  constructor
  · intro h R
    have e := congrArg (familyLawEquiv I F) (h R)
    rw [actual_family_action_square,actual_family_completed_square] at e
    exact e
  · intro h R
    apply (familyLawEquiv I F).injective
    rw [actual_family_action_square,actual_family_completed_square]
    exact h R

theorem actual_exists_family_fixed_law_iff (Y : ChargedSM.YukawaParameters I) :
    (∃ F : GenerationPacket.OriginalFamilyBasis I,
      ∀ R : SU2,familyCustodialAction I F R (completedYukawa I Y)=completedYukawa I Y) ↔
    ∃ F : GenerationPacket.OriginalFamilyBasis I,
      (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down ∧
        (chiralFamilyTransform I F Y).chargedLepton=0 := by
  exact exists_congr (fun F => actual_family_fixed_law_iff I F Y)

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
