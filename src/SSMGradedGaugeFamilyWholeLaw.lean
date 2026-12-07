import SSMGradedGaugeFamilyCharged
import SSMGradedGaugeFamilyNeutral
import SSMGradedGaugeFamilyEquiv

/-! Joint charged plus D5 law in the SAME retained H,L algebra. The physical
Dirac and neutral family conventions receive a single invertible field map.
This is distinct from the minimal renormalizable charged-only branch. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def physicalChargedD5Law (Y : ChargedSM.YukawaParameters I) (κ : Matrix I I ℂ) :
    ChargedSM.LawAlgebra I := physicalChargedLaw I Y+realNeutralWeinbergOperation I κ

omit [DecidableEq I] in
theorem physical_charged_D5_gauge_invariant (Y : ChargedSM.YukawaParameters I)
    (κ : Matrix I I ℂ) (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (physicalChargedD5Law I Y κ)=physicalChargedD5Law I Y κ := by
  rw [physicalChargedD5Law,map_add,physical_charged_law_gauge_invariant,
    actual_real_neutral_invariant]

omit [DecidableEq I] in
theorem physical_charged_D5_self_conjugate (Y : ChargedSM.YukawaParameters I)
    (κ : Matrix I I ℂ) :
    actualRetainedHc I (physicalChargedD5Law I Y κ)=physicalChargedD5Law I Y κ := by
  rw [physicalChargedD5Law,actual_retained_hc_add,physical_charged_law_self_conjugate,
    actual_real_neutral_self_conjugate]

theorem physical_charged_D5_field_family_square (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) (κ : Matrix I I ℂ) :
    fullFamilyLawMap I F
      (physicalChargedD5Law I (physicalDiracFamilyRebase I F Y)
        (originalKappaRebase I F.leptonLeft κ))=physicalChargedD5Law I Y κ := by
  rw [physicalChargedD5Law,map_add,physical_charged_field_family_square,
    full_original_real_neutral_field_family_square]
  rfl

theorem physical_charged_D5_equiv_square (F : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) (κ : Matrix I I ℂ) :
    fullFamilyLawEquiv I F
      (physicalChargedD5Law I (physicalDiracFamilyRebase I F Y)
        (originalKappaRebase I F.leptonLeft κ))=physicalChargedD5Law I Y κ :=
  physical_charged_D5_field_family_square I F Y κ

end AASCKleinGordon.StructuralSM.GradedGauge
