import SSMCommonBosonicJetEvenAction
import SSMFermionJetFirstAlgebra

/-! A common coefficient ring for the SAME Higgs and all independent odd
first jets. The complete accepted fermion law embeds and retracts, and its
whole first-jet action square is derived on every algebra element. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CommonBosonicJet
open BosonicJet GradedGauge
open scoped TensorProduct
universe u

abbrev CommonJetLaw (I : Type u) := HiggsJetPolynomial ⊗[ℂ]
  ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)

def commonTensorInclude (I : Type u) : FermionJetTensorLaw I →ₐ[ℂ] CommonJetLaw I :=
  Algebra.TensorProduct.map oldEvenIncludeAlg (AlgHom.id ℂ _)

def commonTensorRetract (I : Type u) : CommonJetLaw I →ₐ[ℂ] FermionJetTensorLaw I :=
  Algebra.TensorProduct.map oldEvenRetractAlg (AlgHom.id ℂ _)

theorem actual_common_tensor_retraction (I : Type u) (x : FermionJetTensorLaw I) :
    commonTensorRetract I (commonTensorInclude I x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    simp only [commonTensorInclude, commonTensorRetract,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change oldEvenRetract (oldEvenInclude p) ⊗ₜ[ℂ] z = p ⊗ₜ[ℂ] z
    rw [old_even_retraction]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem actual_common_tensor_include_injective (I : Type u) :
    Function.Injective (commonTensorInclude I) :=
  Function.LeftInverse.injective (actual_common_tensor_retraction I)

def commonFermionLawInclude (I : Type u) : FermionJetLaw I →ₐ[ℂ] CommonJetLaw I :=
  (commonTensorInclude I).comp (fermionJetTensorEquiv I).toAlgHom

def commonFermionLawRetract (I : Type u) : CommonJetLaw I →ₐ[ℂ] FermionJetLaw I :=
  (fermionJetTensorEquiv I).symm.toAlgHom.comp (commonTensorRetract I)

theorem actual_common_fermion_law_retraction (I : Type u) (x : FermionJetLaw I) :
    commonFermionLawRetract I (commonFermionLawInclude I x) = x := by
  simp only [commonFermionLawRetract, commonFermionLawInclude, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_eq_coe, actual_common_tensor_retraction]
  exact (fermionJetTensorEquiv I).symm_apply_apply x

theorem actual_common_fermion_law_include_injective (I : Type u) :
    Function.Injective (commonFermionLawInclude I) :=
  Function.LeftInverse.injective (actual_common_fermion_law_retraction I)

theorem actual_same_coefficient_and_all_odd_jets (I : Type u)
    (p : ChargedSM.EvenPolynomial)
    (z : ExteriorAlgebra ℂ (FermionJetIndex (OddIndex I) →₀ ℂ)) :
    commonTensorInclude I (p ⊗ₜ[ℂ] z) = oldEvenInclude p ⊗ₜ[ℂ] z := rfl

variable (I : Type u) [Fintype I]

abbrev OddFrameDerivative := Fin 4 →
  (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ)

def commonFirstAction (g : ActualGauge.SMGroup) (ce : EvenFrameDerivative)
    (co : OddFrameDerivative I) : CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I :=
  Algebra.TensorProduct.congr
    (evenFirstAction (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g) ce)
    (exteriorAut (fermionJetFirstEquiv ℂ (OddIndex I)
      (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g) co))

theorem actual_common_first_tensor_old_square (g : ActualGauge.SMGroup)
    (ce : EvenFrameDerivative) (co : OddFrameDerivative I) (x : FermionJetTensorLaw I) :
    commonFirstAction I g ce co (commonTensorInclude I x) =
      commonTensorInclude I (actualFermionFirstTensorEquiv I g co x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    change evenFirstAction _ ce (oldEvenInclude p) ⊗ₜ[ℂ] exteriorAut _ z =
      oldEvenInclude (polynomialAut _ p) ⊗ₜ[ℂ] exteriorAut _ z
    rw [actual_even_first_old_coefficient_square]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem actual_common_first_fermion_law_square (g : ActualGauge.SMGroup)
    (ce : EvenFrameDerivative) (co : OddFrameDerivative I) (x : FermionJetLaw I) :
    commonFirstAction I g ce co (commonFermionLawInclude I x) =
      commonFermionLawInclude I (actualFermionFirstLawEquiv I g co x) := by
  unfold commonFermionLawInclude
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe]
  rw [actual_common_first_tensor_old_square]
  simp [actualFermionFirstLawEquiv]

theorem actual_common_first_original_law_square (g : ActualGauge.SMGroup)
    (ce : EvenFrameDerivative) (co : OddFrameDerivative I) (x : ChargedSM.LawAlgebra I) :
    commonFirstAction I g ce co (commonFermionLawInclude I (fermionJetLawInclude I x)) =
      commonFermionLawInclude I (fermionJetLawInclude I (actualRetainedLawAction I g x)) := by
  rw [actual_common_first_fermion_law_square, actual_fermion_first_law_original_square]

theorem actual_common_first_inverse_left (g : ActualGauge.SMGroup)
    (ce : EvenFrameDerivative) (co : OddFrameDerivative I) (x : CommonJetLaw I) :
    (commonFirstAction I g ce co).symm (commonFirstAction I g ce co x) = x :=
  (commonFirstAction I g ce co).symm_apply_apply x

theorem actual_common_first_inverse_right (g : ActualGauge.SMGroup)
    (ce : EvenFrameDerivative) (co : OddFrameDerivative I) (x : CommonJetLaw I) :
    commonFirstAction I g ce co ((commonFirstAction I g ce co).symm x) = x :=
  (commonFirstAction I g ce co).apply_symm_apply x

end AASCKleinGordon.StructuralSM.CommonBosonicJet
