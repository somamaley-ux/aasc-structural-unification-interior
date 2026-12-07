import SSMGradedGaugeProgramInterpretation
import SSMGradedGaugePhysicalHc

/-! The charged law as its actual finite component program in the retained
coefficient-ring exterior algebra. The comparison is proved, not supplied. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v w z
variable {E : Type u} {O : Type v}
variable {B : Type w} {D : Type z} [AddCommGroup B] [Module ℂ B]
  [AddCommGroup D] [Module ℂ D]

def trilinearPostcompose (L : B →ₗ[ℂ] D)
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B) :
    (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] D where
  toFun e := {
    toFun := fun o => L.comp (T e o)
    map_add' := by intros;ext;simp
    map_smul' := by intros;ext;simp }
  map_add' := by intros;ext;simp
  map_smul' := by intros;ext;simp

theorem trilinear_postcompose_apply (L : B →ₗ[ℂ] D)
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (e : E →₀ ℂ) (o p : O →₀ ℂ) : trilinearPostcompose L T e o p=L (T e o p) := rfl

theorem trilinear_image_postcompose [Fintype E] [Fintype O]
    (L : B →ₗ[ℂ] D)
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (S : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] ℂ) :
    trilinearCoefficientImage (trilinearPostcompose L T) S=
      L (trilinearCoefficientImage T S) := by
  simp only [trilinearCoefficientImage,LinearMap.coe_mk,AddHom.coe_mk,
    trilinear_postcompose_apply,map_sum,map_smul]

variable (I : Type u) [Fintype I]

def retainedMonomialTrilinear :
    (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] (OddIndex I →₀ ℂ) →ₗ[ℂ]
      (OddIndex I →₀ ℂ) →ₗ[ℂ] ChargedSM.LawAlgebra I :=
  trilinearPostcompose (chargedTensorEquiv I).symm.toLinearMap gradedMonomialTrilinear

omit [Fintype I] in
theorem retained_monomial_basis (e : ChargedSM.EvenIndex) (o p : OddIndex I) :
    retainedMonomialTrilinear I (Finsupp.single e 1) (Finsupp.single o 1) (Finsupp.single p 1)=
      algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) (MvPolynomial.X e)*
        ChargedPolynomial.odd ChargedSM.EvenPolynomial o*
          ChargedPolynomial.odd ChargedSM.EvenPolynomial p := by
  apply (chargedTensorEquiv I).injective
  change chargedTensorEquiv I ((chargedTensorEquiv I).symm
    (gradedMonomialTrilinear (Finsupp.single e 1) (Finsupp.single o 1)
      (Finsupp.single p 1)))=_
  rw [AlgEquiv.apply_symm_apply]
  rw [map_mul,map_mul,charged_tensor_coefficient_square,
    charged_tensor_odd_square,charged_tensor_odd_square]
  simp [gradedMonomialTrilinear,polynomialLinear,ChargedPolynomial.odd,
    Algebra.TensorProduct.tmul_mul_tmul]

def chargedComponentProgram (Y : ChargedSM.YukawaParameters I) : ChargedSM.LawAlgebra I :=
  ∑ i : I,∑ j : I,∑ s : Fin 2,∑ t : Fin 2,ChargedSM.epsilon s t •
    (Y.up i j • (∑ c : Fin 3,∑ a : Fin 2,∑ b : Fin 2,ChargedSM.epsilon a b •
      retainedMonomialTrilinear I (Finsupp.single (.inl b) 1)
        (Finsupp.single (.inl (.inl (i,c,a,s),false)) 1)
        (Finsupp.single (.inr (.inl (j,c,t),false)) 1))+
     Y.down i j • (∑ c : Fin 3,∑ a : Fin 2,
      retainedMonomialTrilinear I (Finsupp.single (.inr a) 1)
        (Finsupp.single (.inl (.inl (i,c,a,s),false)) 1)
        (Finsupp.single (.inr (.inr (.inl (j,c,t)),false)) 1))+
     Y.chargedLepton i j • (∑ a : Fin 2,
      retainedMonomialTrilinear I (Finsupp.single (.inr a) 1)
        (Finsupp.single (.inl (.inr (i,a,s),false)) 1)
        (Finsupp.single (.inr (.inr (.inr (j,t)),false)) 1)))

theorem charged_component_program_square (Y : ChargedSM.YukawaParameters I) :
    chargedComponentProgram I Y=ChargedSM.chargedOperation I Y := by
  classical
  have h := trilinear_image_postcompose (chargedTensorEquiv I).symm.toLinearMap
    gradedMonomialTrilinear (componentScalarTensor I Y)
  rw [charged_component_interpretation] at h
  simp only [AlgEquiv.toLinearMap_apply,AlgEquiv.symm_apply_apply] at h
  rw [← h]
  simp only [componentScalarTensor,map_sum,map_smul,map_add,
    trilinear_coefficient_image_monomial]
  rfl

end AASCKleinGordon.StructuralSM.GradedGauge
