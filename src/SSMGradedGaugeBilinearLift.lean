import SSMGradedGaugeInvariantLift

/-! Actual finite bilinear lifting into the existing even/odd field algebra.
The scalar identity in the generic theorem is a premise to be proved for the
actual LH contraction in the next module, not a new physical certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v w
variable {E : Type u} {O : Type v} [Fintype E] [Fintype O]
variable {B : Type w} [AddCommGroup B] [Module ℂ B]

theorem finite_bilinear_expansion
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B) (x : E →₀ ℂ) (y : O →₀ ℂ) :
    T x y=∑ a : E × O,(x a.1*y a.2) •
      T (Finsupp.single a.1 1) (Finsupp.single a.2 1) := by
  have hx := congrArg (fun F : (O →₀ ℂ) →ₗ[ℂ] B => F y)
    (linear_free_expansion T x)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply] at hx
  rw [hx]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [linear_free_expansion (T (Finsupp.single i 1)) y,Finset.smul_sum]
  simp only [smul_smul]

def bilinearCoefficientEvaluation (C : E × O → ℂ) (x : E → ℂ) (y : O → ℂ) : ℂ :=
  ∑ a,C a*x a.1*y a.2

@[simp] theorem bilinear_coefficient_evaluation_basis [DecidableEq E] [DecidableEq O]
    (C : E × O → ℂ) (i : E) (j : O) :
    bilinearCoefficientEvaluation C (Pi.single i 1) (Pi.single j 1)=C (i,j) := by
  classical
  simp [bilinearCoefficientEvaluation,Fintype.sum_prod_type,Pi.single_apply]

def bilinearTensorImage (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B)
    (C : E × O → ℂ) : B :=
  ∑ a,C a • T (Finsupp.single a.1 1) (Finsupp.single a.2 1)

theorem bilinear_tensor_image_transform
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B) (C : E × O → ℂ)
    (f : (E →₀ ℂ) →ₗ[ℂ] (E →₀ ℂ)) (g : (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ)) :
    (∑ a : E × O,C a • T (f (Finsupp.single a.1 1)) (g (Finsupp.single a.2 1)))=
      bilinearTensorImage T (fun b => ∑ a : E × O,
        C a*f (Finsupp.single a.1 1) b.1*g (Finsupp.single a.2 1) b.2) := by
  have he : (∑ a : E × O,C a • T (f (Finsupp.single a.1 1))
      (g (Finsupp.single a.2 1)))=
      ∑ a : E × O,C a • ∑ b : E × O,
        (f (Finsupp.single a.1 1) b.1*g (Finsupp.single a.2 1) b.2) •
          T (Finsupp.single b.1 1) (Finsupp.single b.2 1) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [finite_bilinear_expansion]
  rw [he]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  unfold bilinearTensorImage
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ring

def gradedMonomialBilinear : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ]
    MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) where
  toFun x := {
    toFun := fun y => polynomialLinear x ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ y
    map_add' := by intros;simp [TensorProduct.tmul_add]
    map_smul' := by intros;simp [TensorProduct.tmul_smul] }
  map_add' := by intros;ext y;simp [TensorProduct.add_tmul]
  map_smul' := by intros;ext y;simp [TensorProduct.smul_tmul']

variable {G : Type*} [Group G]

omit [Fintype E] [Fintype O] in
theorem whole_algebra_action_bilinear
    (even : G →* ((E →₀ ℂ) ≃ₗ[ℂ] (E →₀ ℂ)))
    (odd : G →* ((O →₀ ℂ) ≃ₗ[ℂ] (O →₀ ℂ))) (g : G)
    (x : E →₀ ℂ) (y : O →₀ ℂ) :
    wholeAlgebraAction even odd g (polynomialLinear x ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ y)=
      polynomialLinear (even g x) ⊗ₜ[ℂ] ExteriorAlgebra.ι ℂ (odd g y) := by
  simp [wholeAlgebraAction]

theorem graded_bilinear_tensor_invariant
    (even : G →* ((E → ℂ) ≃ₗ[ℂ] (E → ℂ)))
    (odd : G →* ((O → ℂ) ≃ₗ[ℂ] (O → ℂ))) (g : G) (C : E × O → ℂ)
    (hC : ∀ (x : E → ℂ) (y : O → ℂ),
      bilinearCoefficientEvaluation C (even g⁻¹ x) (odd g⁻¹ y)=
        bilinearCoefficientEvaluation C x y) :
    wholeAlgebraAction (freeCoordinateDualRepresentation E even)
      (freeCoordinateDualRepresentation O odd) g
      (bilinearTensorImage gradedMonomialBilinear C)=
        bilinearTensorImage gradedMonomialBilinear C := by
  classical
  change wholeAlgebraAction (freeCoordinateDualRepresentation E even)
      (freeCoordinateDualRepresentation O odd) g
      (∑ a : E × O,C a • gradedMonomialBilinear
        (Finsupp.single a.1 1) (Finsupp.single a.2 1))=_
  simp only [map_sum,map_smul]
  simp only [gradedMonomialBilinear,LinearMap.coe_mk,AddHom.coe_mk,
    whole_algebra_action_bilinear]
  change (∑ a : E × O,C a • gradedMonomialBilinear
      (freeCoordinateDualRepresentation E even g (Finsupp.single a.1 1))
      (freeCoordinateDualRepresentation O odd g (Finsupp.single a.2 1)))=_
  have ht := bilinear_tensor_image_transform gradedMonomialBilinear C
    (freeCoordinateDualRepresentation E even g).toLinearMap
    (freeCoordinateDualRepresentation O odd g).toLinearMap
  apply ht.trans
  apply congrArg (bilinearTensorImage gradedMonomialBilinear)
  funext b
  simp only [LinearEquiv.coe_coe,coordinate_dual_basis]
  change bilinearCoefficientEvaluation C (even g⁻¹ (Pi.single b.1 1))
    (odd g⁻¹ (Pi.single b.2 1))=C b
  rw [hC,bilinear_coefficient_evaluation_basis]

end AASCKleinGordon.StructuralSM.GradedGauge
