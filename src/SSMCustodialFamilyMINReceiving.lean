import SSMCustodialFamilyKineticReceiving
import SSMCustodialMatterActionComposition

/-! MIN custodial receiving modulo ACTUAL constant five-family arrows.
The original whole field/common first-jet actions are conjugated by constructed
family equivalences. Coefficient alignment is reflected from the law, not
replaced with an invariant-law certificate. No physical source quotient is
claimed, and the original no-neutrino MIN carrier is unchanged. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge CustodialMatter CustodialScalar CommonBosonicJet BosonicJet PhysicalOperative AASCSemanticExhaustion
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

theorem actual_family_chiral_composition (F G : GenerationPacket.OriginalFamilyBasis I)
    (Y : ChargedSM.YukawaParameters I) :
    chiralFamilyTransform I G (chiralFamilyTransform I F Y)=
      chiralFamilyTransform I (familyBasisProduct I F G) Y := by
  apply ChargedSM.actual_charged_tensor_reconstruction I
  calc
    _=fullFamilyLawMap I G (ChargedSM.chargedOperation I (chiralFamilyTransform I F Y)) :=
      (full_family_charged_polynomial_transform I G _).symm
    _=fullFamilyLawMap I G (fullFamilyLawMap I F (ChargedSM.chargedOperation I Y)) :=
      congrArg (fullFamilyLawMap I G) (full_family_charged_polynomial_transform I F Y).symm
    _=fullFamilyLawMap I (familyBasisProduct I F G) (ChargedSM.chargedOperation I Y) :=
      DFunLike.congr_fun (full_family_law_composition I F G) _
    _=_ := full_family_charged_polynomial_transform I _ Y

theorem actual_family_basis_product_assoc (F G H : GenerationPacket.OriginalFamilyBasis I) :
    familyBasisProduct I (familyBasisProduct I F G) H=
      familyBasisProduct I F (familyBasisProduct I G H) := by
  cases F
  cases G
  cases H
  simp [familyBasisProduct,mul_assoc]

theorem actual_family_basis_one_left (F : GenerationPacket.OriginalFamilyBasis I) :
    familyBasisProduct I (familyBasisOne I) F=F := by
  cases F
  simp [familyBasisProduct,familyBasisOne]

def MINAlignedInSomeFamily (Y : ChargedSM.YukawaParameters I) : Prop :=
  ∃ F : GenerationPacket.OriginalFamilyBasis I,
    (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down ∧
      (chiralFamilyTransform I F Y).chargedLepton=0

theorem actual_MIN_alignment_is_basis_invariant
    (G : GenerationPacket.OriginalFamilyBasis I) (Y : ChargedSM.YukawaParameters I) :
    MINAlignedInSomeFamily I (chiralFamilyTransform I G Y) ↔ MINAlignedInSomeFamily I Y := by
  constructor
  · rintro ⟨F,h⟩
    refine ⟨familyBasisProduct I G F,?_⟩
    rw [actual_family_chiral_composition] at h
    exact h
  · rintro ⟨F,h⟩
    refine ⟨familyBasisProduct I (familyBasisInverse I G) F,?_⟩
    have hc := actual_family_chiral_composition I G
      (familyBasisProduct I (familyBasisInverse I G) F) Y
    have hp : familyBasisProduct I G (familyBasisProduct I (familyBasisInverse I G) F)=F := by
      rw [← actual_family_basis_product_assoc,family_basis_inverse_right,actual_family_basis_one_left]
    rw [hp] at hc
    rw [hc]
    exact h

def standardFirstCustodialHom : SU2 →* (FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I) :=
  transportAlgebraAction (rightFirstTensorHom I) (fermionJetTensorEquiv I)

omit [DecidableEq I] in
theorem actual_standard_first_hom (R : SU2) (x : FermionJetLaw I) :
    standardFirstCustodialHom I R x=rightFirstLaw I R x := by
  change (fermionJetTensorEquiv I).symm
      (rightFirstTensorHom I R (fermionJetTensorEquiv I x))=rightFirstLaw I R x
  rw [← actual_right_first_tensor_hom]
  rfl

def familyFirstCustodialHom (F : GenerationPacket.OriginalFamilyBasis I) :
    SU2 →* (FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I) :=
  transportAlgebraAction (standardFirstCustodialHom I) (familyFirstLawEquiv I F)

theorem actual_family_first_custodial_square (F : GenerationPacket.OriginalFamilyBasis I)
    (R : SU2) (x : FermionJetLaw I) :
    familyFirstLawEquiv I F (familyFirstCustodialHom I F R x)=
      rightFirstLaw I R (familyFirstLawEquiv I F x) := by
  rw [familyFirstCustodialHom,transport_algebra_action_square,actual_standard_first_hom]

theorem actual_family_MIN_completed_invariance_iff
    (F : GenerationPacket.OriginalFamilyBasis I) (sigma : FermionSpinConvention)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,familyFirstCustodialHom I F R (minimalCompletedLaw I sigma p A Y)=
      minimalCompletedLaw I sigma p A Y) ↔
      (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down ∧
        (chiralFamilyTransform I F Y).chargedLepton=0 := by
  rw [← actual_MIN_completed_kinetic_law_invariance_iff I sigma p A (chiralFamilyTransform I F Y)]
  constructor
  · intro h R
    have e := congrArg (familyFirstLawEquiv I F) (h R)
    rw [actual_family_first_custodial_square,actual_family_MIN_completed_transport] at e
    exact e
  · intro h R
    apply (familyFirstLawEquiv I F).injective
    rw [actual_family_first_custodial_square,actual_family_MIN_completed_transport]
    exact h R

def familyCommonCustodialHom (F : GenerationPacket.OriginalFamilyBasis I) :
    SU2 →* (CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I) :=
  transportAlgebraAction (rightCommonHom I) (familyCommonEquiv I F)

theorem actual_family_common_custodial_square (F : GenerationPacket.OriginalFamilyBasis I)
    (R : SU2) (x : CommonJetLaw I) :
    familyCommonEquiv I F (familyCommonCustodialHom I F R x)=
      rightCommonAction I R (familyCommonEquiv I F x) := by
  rw [familyCommonCustodialHom,transport_algebra_action_square,← actual_right_common_hom]

theorem actual_family_common_even_fixed (F : GenerationPacket.OriginalFamilyBasis I)
    (P : HiggsJetPolynomial) :
    familyCommonEquiv I F (P ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)))=
      P ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) := by
  change P ⊗ₜ[ℂ] exteriorAut (familyFirstFree I F) 1=_
  rw [map_one]

theorem actual_family_common_custodial_even_square
    (F : GenerationPacket.OriginalFamilyBasis I) (R : SU2) (P : HiggsJetPolynomial) :
    familyCommonCustodialHom I F R
      (P ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)))=
      evenFirstAction (evenRightFree R) (fun _ => 0) P ⊗ₜ[ℂ]
        (1 : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) := by
  apply (familyCommonEquiv I F).injective
  rw [actual_family_common_custodial_square,actual_family_common_even_fixed,
    actual_family_common_even_fixed]
  change evenFirstAction (evenRightFree R) (fun _ => 0) P ⊗ₜ[ℂ]
    exteriorAut _ 1=_
  rw [map_one]

theorem actual_family_MIN_common_transport (F : GenerationPacket.OriginalFamilyBasis I)
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    familyCommonEquiv I F (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
      commonFermionLawInclude I (minimalCompletedLaw I sigma p A (chiralFamilyTransform I F Y)) := by
  rw [actual_family_common_first_law_square,actual_family_MIN_completed_transport]

theorem actual_family_MIN_common_invariance_iff
    (F : GenerationPacket.OriginalFamilyBasis I) (sigma : FermionSpinConvention)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,familyCommonCustodialHom I F R
      (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
        commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y)) ↔
      (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down ∧
        (chiralFamilyTransform I F Y).chargedLepton=0 := by
  rw [← actual_MIN_common_fermion_invariance_iff I sigma p A (chiralFamilyTransform I F Y)]
  constructor
  · intro h R
    have e := congrArg (familyCommonEquiv I F) (h R)
    rw [actual_family_common_custodial_square,actual_family_MIN_common_transport] at e
    exact e
  · intro h R
    apply (familyCommonEquiv I F).injective
    rw [actual_family_common_custodial_square,actual_family_MIN_common_transport]
    exact h R

theorem actual_family_same_formed_MIN_common_response
    (F : GenerationPacket.OriginalFamilyBasis I) (sigma : FermionSpinConvention)
    (law : LocalLaw.LocalLawParameters) (G : NativeRealMatrix)
    (p : AASCSemanticExhaustion.CoordinatePoint) (A : FormedConnectionAt p)
    (Y : ChargedSM.YukawaParameters I)
    (hup : (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down)
    (he : (chiralFamilyTransform I F Y).chargedLepton=0)
    (H : Higgs) (dH : Fin 4 → Higgs) (R : SU2) :
    familyCommonCustodialHom I F R
      (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
        commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y) ∧
    weakLimitGaugeHiggsDensity law G p A (action 1 R⁻¹ H)
      (fun mu => action 1 R⁻¹ (dH mu))=weakLimitGaugeHiggsDensity law G p A H dH := by
  exact ⟨(actual_family_MIN_common_invariance_iff I F sigma p A Y).mpr ⟨hup,he⟩ R,
    actual_same_formed_weak_gauge_higgs_right_invariance law G p A R⁻¹ H dH⟩

theorem actual_exists_family_MIN_common_invariance_iff
    (sigma : FermionSpinConvention) (p : AASCSemanticExhaustion.CoordinatePoint)
    (A : FormedConnectionAt p) (Y : ChargedSM.YukawaParameters I) :
    (∃ F : GenerationPacket.OriginalFamilyBasis I,∀ R : SU2,familyCommonCustodialHom I F R
      (commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y))=
        commonFermionLawInclude I (minimalCompletedLaw I sigma p A Y)) ↔
    ∃ F : GenerationPacket.OriginalFamilyBasis I,
      (chiralFamilyTransform I F Y).up=(chiralFamilyTransform I F Y).down ∧
        (chiralFamilyTransform I F Y).chargedLepton=0 := by
  exact exists_congr (fun F => actual_family_MIN_common_invariance_iff I F sigma p A Y)

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
