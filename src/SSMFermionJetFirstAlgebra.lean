import SSMFermionJetFirstFrameEquiv
import SSMFermionJetTensorAction

/-! The triangular first-jet substitution acts on the WHOLE graded
algebra. The SAME derivative-free law is included conservatively and its
actual gauge square is derived on every algebra element, before any
particular kinetic covariance or source-realization claim. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u

theorem fermion_jet_first_exterior_original_square (K : Type u)
    (f : (K →₀ ℂ) ≃ₗ[ℂ] (K →₀ ℂ))
    (c : Fin 4 → (K →₀ ℂ) →ₗ[ℂ] (K →₀ ℂ)) (x : ExteriorAlgebra ℂ (K →₀ ℂ)) :
    exteriorAut (fermionJetFirstEquiv ℂ K f c) (fermionJetExteriorInclude ℂ K x)=
      fermionJetExteriorInclude ℂ K (exteriorAut f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap z => simp only [AlgEquiv.commutes,AlgHom.commutes]
  | ι x =>
    simp only [fermionJetExteriorInclude,ExteriorAlgebra.map_apply_ι,
      exterior_aut_generator,fermion_jet_first_equiv_value]
  | mul x y hx hy => simp only [map_mul,hx,hy]
  | add x y hx hy => simp only [map_add,hx,hy]

variable (I : Type u) [Fintype I]

def actualFermionFirstTensorEquiv (g : ActualGauge.SMGroup)
    (c : Fin 4 → (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ)) :
    FermionJetTensorLaw I ≃ₐ[ℂ] FermionJetTensorLaw I :=
  Algebra.TensorProduct.congr
    (polynomialAut (freeCoordinateDualRepresentation ChargedSM.EvenIndex physicalEvenRepresentation g))
    (exteriorAut (fermionJetFirstEquiv ℂ (OddIndex I)
      (freeCoordinateDualRepresentation (OddIndex I) (physicalOddRepresentation I) g) c))

def actualFermionFirstLawEquiv (g : ActualGauge.SMGroup)
    (c : Fin 4 → (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ)) :
    FermionJetLaw I ≃ₐ[ℂ] FermionJetLaw I :=
  (fermionJetTensorEquiv I).trans ((actualFermionFirstTensorEquiv I g c).trans
    (fermionJetTensorEquiv I).symm)

theorem actual_fermion_first_tensor_original_square (g : ActualGauge.SMGroup)
    (c : Fin 4 → (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ)) (x : ChargedTensorAlgebra I) :
    actualFermionFirstTensorEquiv I g c
      (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) x)=
      fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I) (actualGradedAction I g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p y =>
    change polynomialAut _ p ⊗ₜ[ℂ]
      exteriorAut _ (fermionJetExteriorInclude ℂ (OddIndex I) y)=
      polynomialAut _ p ⊗ₜ[ℂ] fermionJetExteriorInclude ℂ (OddIndex I) (exteriorAut _ y)
    rw [fermion_jet_first_exterior_original_square]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem actual_fermion_first_law_original_square (g : ActualGauge.SMGroup)
    (c : Fin 4 → (OddIndex I →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ)) (x : ChargedSM.LawAlgebra I) :
    actualFermionFirstLawEquiv I g c (fermionJetLawInclude I x)=
      fermionJetLawInclude I (actualRetainedLawAction I g x) := by
  apply (fermionJetTensorEquiv I).injective
  simp only [actualFermionFirstLawEquiv,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  change actualFermionFirstTensorEquiv I g c
    (exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ x))=
      exteriorTensorEquiv _ _ (fermionJetExteriorInclude _ _ (actualRetainedLawAction I g x))
  rw [fermion_jet_tensor_original_square,fermion_jet_tensor_original_square,
    actual_fermion_first_tensor_original_square]
  exact congrArg (fermionJetTensorInclude ChargedSM.EvenPolynomial (OddIndex I))
    (actual_retained_law_action_square I g x).symm

end AASCKleinGordon.StructuralSM.GradedGauge
