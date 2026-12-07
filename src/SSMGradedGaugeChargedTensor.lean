import SSMGradedGaugeInvariantLift
import SSMGradedGaugeChargedCoefficients
import SSMGradedGaugePhysicalAction

/-! Exact finite coefficient-tensor comparison; all finite-sum mechanics are
proved on abstract carriers before the actual retained law is instantiated. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u

def crossCoefficientTensor {E L R : Type*} (v : L → R → E →₀ ℂ) :
    TripleIndex E (Sum L R) → ℂ
  | (e,.inl l,.inr r) => v l r e
  | _ => 0

theorem sum_triple_indices {E O A : Type*} [Fintype E] [Fintype O]
    [AddCommMonoid A] (f : E × O × O → A) :
    (∑ a,f a)=∑ e : E,∑ o : O,∑ p : O,f (e,o,p) := by
  simp only [Fintype.sum_prod_type]

theorem finite_cross_tensor_image {E L R B : Type*} [Fintype E] [Fintype L] [Fintype R]
    [AddCommGroup B] [Module ℂ B]
    (T : (E →₀ ℂ) →ₗ[ℂ] (Sum L R →₀ ℂ) →ₗ[ℂ] (Sum L R →₀ ℂ) →ₗ[ℂ] B)
    (v : L → R → E →₀ ℂ) :
    finiteTensorImage T (crossCoefficientTensor v)=
      ∑ l : L,∑ r : R,T (v l r) (Finsupp.single (.inl l) 1) (Finsupp.single (.inr r) 1) := by
  classical
  have hsplit (e : E) :
      (∑ o : Sum L R,∑ p : Sum L R,crossCoefficientTensor v (e,o,p) •
        T (Finsupp.single e 1) (Finsupp.single o 1) (Finsupp.single p 1))=
      ∑ l : L,∑ r : R,v l r e • T
        (Finsupp.single e 1) (Finsupp.single (.inl l) 1) (Finsupp.single (.inr r) 1) := by
    simp only [Fintype.sum_sum_type,crossCoefficientTensor,zero_smul,
      Finset.sum_const_zero,add_zero,zero_add]
  unfold finiteTensorImage
  rw [sum_triple_indices]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have h := congrArg (fun F : (Sum L R →₀ ℂ) →ₗ[ℂ] (Sum L R →₀ ℂ) →ₗ[ℂ] B =>
      F (Finsupp.single (.inl l) 1) (Finsupp.single (.inr r) 1)) (linear_free_expansion T (v l r))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply] at h
  exact h.symm

variable (I : Type u) [Fintype I]

def chargedCoefficientTensor (Y : ChargedSM.YukawaParameters I) :
    TripleIndex ChargedSM.EvenIndex (OddIndex I) → ℂ :=
  crossCoefficientTensor (chargedCoefficientVector I Y)

theorem charged_tensor_image_square (Y : ChargedSM.YukawaParameters I) :
    finiteTensorImage gradedMonomialTrilinear (chargedCoefficientTensor I Y)=
      chargedTensorEquiv I (ChargedSM.chargedOperation I Y) := by
  classical
  refine Eq.trans ?_ (charged_operation_tensor_square I Y).symm
  calc
    finiteTensorImage gradedMonomialTrilinear (chargedCoefficientTensor I Y)=
      ∑ l : ChargedSM.LeftOdd I,∑ r : ChargedSM.RightOdd I,
        gradedMonomialTrilinear (chargedCoefficientVector I Y l r)
          (Finsupp.single (.inl l) 1) (Finsupp.single (.inr r) 1) :=
      finite_cross_tensor_image gradedMonomialTrilinear (chargedCoefficientVector I Y)
    _=_ := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      change polynomialLinear (chargedCoefficientVector I Y l r) ⊗ₜ[ℂ]
        (ChargedPolynomial.odd ℂ (Sum.inl l : OddIndex I)*ChargedPolynomial.odd ℂ (Sum.inr r : OddIndex I))=_
      rw [charged_coefficient_vector_square]

end AASCKleinGordon.StructuralSM.GradedGauge
