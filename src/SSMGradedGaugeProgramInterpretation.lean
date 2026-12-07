import SSMGradedGaugeScalarTensor

/-! Linear interpretation of the already-proved charged scalar coefficient
table in an arbitrary target trilinear algebra. This is a coefficient-table
construction, not evaluation of odd generators in the scalar field. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v w
variable {E : Type u} {O : Type v} [Fintype E] [Fintype O]
variable {B : Type w} [AddCommGroup B] [Module ℂ B]

def trilinearCoefficientImage
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B) :
    ((E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] B where
  toFun S := ∑ a : TripleIndex E O,
    S (Finsupp.single a.1 1) (Finsupp.single a.2.1 1) (Finsupp.single a.2.2 1) •
      T (Finsupp.single a.1 1) (Finsupp.single a.2.1 1) (Finsupp.single a.2.2 1)
  map_add' S R := by simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c S := by
    simp only [LinearMap.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem trilinear_coefficient_image_monomial [DecidableEq E] [DecidableEq O]
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (e : E) (o p : O) :
    trilinearCoefficientImage T (scalarMonomial e o p)=
      T (Finsupp.single e 1) (Finsupp.single o 1) (Finsupp.single p 1) := by
  classical
  simp [trilinearCoefficientImage,scalar_monomial_apply,Fintype.sum_prod_type,
    Finsupp.single_apply]

variable (I : Type u) [Fintype I]

theorem charged_component_interpretation
    (Y : ChargedSM.YukawaParameters I) :
    trilinearCoefficientImage gradedMonomialTrilinear (componentScalarTensor I Y)=
      chargedTensorEquiv I (ChargedSM.chargedOperation I Y) := by
  change finiteTensorImage gradedMonomialTrilinear
    (fun a => componentScalarTensor I Y (Finsupp.single a.1 1)
      (Finsupp.single a.2.1 1) (Finsupp.single a.2.2 1))=_
  simp_rw [component_scalar_tensor_basis]
  exact charged_tensor_image_square I Y

end AASCKleinGordon.StructuralSM.GradedGauge
