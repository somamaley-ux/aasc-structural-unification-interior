import SSMCustodialFamilyScalarExtension
import SSMCustodialMatterCommonMINReceiving

/-! The SAME actual five-family map on all four derivative slots and the
whole common Higgs/fermion first-jet algebra. The old-law receiving square is
proved by scalar extension and universal tensor/exterior induction. No kinetic
invariance conclusion is received or asserted in this interface. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialFamilyReception
open GradedGauge CommonBosonicJet BosonicJet
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I] [DecidableEq I]

def familyFirstFree (F : GenerationPacket.OriginalFamilyBasis I) :
    (FermionJetIndex (OddIndex I) →₀ ℂ) ≃ₗ[ℂ]
      (FermionJetIndex (OddIndex I) →₀ ℂ) :=
  fermionJetFirstEquiv ℂ (OddIndex I) (familyFreeEquiv I F) (fun _ => 0)

def familyFirstTensorEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    FermionJetTensorLaw I ≃ₐ[ℂ] FermionJetTensorLaw I :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : ChargedSM.EvenPolynomial ≃ₐ[ℂ] ChargedSM.EvenPolynomial)
    (exteriorAut (familyFirstFree I F))

def familyFirstLawEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I :=
  (fermionJetTensorEquiv I).trans ((familyFirstTensorEquiv I F).trans
    (fermionJetTensorEquiv I).symm)

theorem actual_family_first_tensor_square (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetLaw I) :
    fermionJetTensorEquiv I (familyFirstLawEquiv I F x)=
      familyFirstTensorEquiv I F (fermionJetTensorEquiv I x) := by
  exact (fermionJetTensorEquiv I).apply_symm_apply _

theorem actual_family_first_tensor_original_square (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedTensorAlgebra I) :
    familyFirstTensorEquiv I F
      (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) x)=
      fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) (familyTensorEquiv I F x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p y =>
    change p ⊗ₜ[ℂ] exteriorAut (familyFirstFree I F)
        (fermionJetExteriorInclude ℂ (OddIndex I) y)=
      p ⊗ₜ[ℂ] fermionJetExteriorInclude ℂ (OddIndex I) (exteriorAut (familyFreeEquiv I F) y)
    rw [familyFirstFree,fermion_jet_first_exterior_original_square]

theorem actual_family_first_law_original_square (F : GenerationPacket.OriginalFamilyBasis I)
    (x : ChargedSM.LawAlgebra I) :
    familyFirstLawEquiv I F (fermionJetLawInclude I x)=
      fermionJetLawInclude I (familyLawEquiv I F x) := by
  apply (fermionJetTensorEquiv I).injective
  rw [actual_family_first_tensor_square]
  change familyFirstTensorEquiv I F
      (exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ x))=
    exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ (familyLawEquiv I F x))
  rw [fermion_jet_tensor_original_square,fermion_jet_tensor_original_square,
    actual_family_first_tensor_original_square]
  exact congrArg (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I))
    (actual_family_equiv_scalar_extension_square I F x).symm

def familyCommonEquiv (F : GenerationPacket.OriginalFamilyBasis I) :
    CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : HiggsJetPolynomial ≃ₐ[ℂ] HiggsJetPolynomial)
    (exteriorAut (familyFirstFree I F))

theorem actual_family_common_tensor_old_square (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetTensorLaw I) :
    familyCommonEquiv I F (commonTensorInclude I x)=
      commonTensorInclude I (familyFirstTensorEquiv I F x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul p z => rfl

theorem actual_family_common_first_law_square (F : GenerationPacket.OriginalFamilyBasis I)
    (x : FermionJetLaw I) :
    familyCommonEquiv I F (commonFermionLawInclude I x)=
      commonFermionLawInclude I (familyFirstLawEquiv I F x) := by
  unfold commonFermionLawInclude
  simp only [AlgHom.comp_apply,AlgEquiv.toAlgHom_eq_coe]
  rw [actual_family_common_tensor_old_square]
  exact congrArg (commonTensorInclude I) (actual_family_first_tensor_square I F x).symm

theorem actual_family_common_entire_original_square
    (F : GenerationPacket.OriginalFamilyBasis I) (x : ChargedSM.LawAlgebra I) :
    familyCommonEquiv I F (commonFermionLawInclude I (fermionJetLawInclude I x))=
      commonFermionLawInclude I (fermionJetLawInclude I (familyLawEquiv I F x)) := by
  rw [actual_family_common_first_law_square,actual_family_first_law_original_square]

theorem actual_family_first_value (F : GenerationPacket.OriginalFamilyBasis I)
    (x : OddIndex I →₀ ℂ) :
    familyFirstFree I F (fermionJetInsert ℂ (OddIndex I) none x)=
      fermionJetInsert ℂ (OddIndex I) none (familyFreeEquiv I F x) :=
  fermion_jet_first_equiv_value ℂ (OddIndex I) _ _ _

theorem actual_family_first_derivative (F : GenerationPacket.OriginalFamilyBasis I)
    (mu : Fin 4) (x : OddIndex I →₀ ℂ) :
    familyFirstFree I F (fermionJetInsert ℂ (OddIndex I) (some mu) x)=
      fermionJetInsert ℂ (OddIndex I) (some mu) (familyFreeEquiv I F x) := by
  change fermionJetFirstEquiv ℂ (OddIndex I) (familyFreeEquiv I F) (fun _ => 0)
      (fermionJetInsert ℂ (OddIndex I) (some mu) x)=_
  rw [fermion_jet_first_equiv_derivative,LinearMap.zero_apply,map_zero,add_zero]

end AASCKleinGordon.StructuralSM.CustodialFamilyReception
