import SSMGradedGaugeFiniteTensor

/-! Finite multilinear coefficient lifting. This proves a whole-polynomial
consequence of an actual scalar coefficient identity; it does not assume an
invariant exterior-algebra map or an exterior basis. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u v
variable {E : Type u} {O : Type v}

def gradedMonomialTrilinear :
    (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ]
      MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ) where
  toFun x := {
    toFun := fun y => {
      toFun := fun z => polynomialLinear x ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ z)
      map_add' := by intros;simp [mul_add,TensorProduct.tmul_add]
      map_smul' := by intros;simp [TensorProduct.tmul_smul] }
    map_add' := by intros;ext z;simp [add_mul,TensorProduct.tmul_add]
    map_smul' := by intros;ext z;simp [TensorProduct.tmul_smul] }
  map_add' := by intros;ext y z;simp [TensorProduct.add_tmul]
  map_smul' := by intros;ext y z;simp [TensorProduct.smul_tmul']

variable [Fintype E] [Fintype O]
variable {G : Type*} [Group G]

theorem graded_tensor_invariant
    (even : G →* ((E → ℂ) ≃ₗ[ℂ] (E → ℂ)))
    (odd : G →* ((O → ℂ) ≃ₗ[ℂ] (O → ℂ)))
    (g : G) (C : TripleIndex E O → ℂ)
    (hC : ∀ (x : E → ℂ) (y z : O → ℂ),
      coefficientEvaluation C (even g⁻¹ x) (odd g⁻¹ y) (odd g⁻¹ z)=
        coefficientEvaluation C x y z) :
    wholeAlgebraAction (freeCoordinateDualRepresentation E even)
      (freeCoordinateDualRepresentation O odd) g
      (finiteTensorImage gradedMonomialTrilinear C)=
        finiteTensorImage gradedMonomialTrilinear C := by
  classical
  change wholeAlgebraAction (freeCoordinateDualRepresentation E even)
      (freeCoordinateDualRepresentation O odd) g
      (∑ a : TripleIndex E O,C a • gradedMonomialTrilinear
        (Finsupp.single a.1 1) (Finsupp.single a.2.1 1) (Finsupp.single a.2.2 1))=_
  simp only [map_sum,map_smul]
  simp only [gradedMonomialTrilinear,LinearMap.coe_mk,AddHom.coe_mk,
    whole_algebra_action_generators]
  change (∑ a : TripleIndex E O,C a • gradedMonomialTrilinear
      (freeCoordinateDualRepresentation E even g (Finsupp.single a.1 1))
      (freeCoordinateDualRepresentation O odd g (Finsupp.single a.2.1 1))
      (freeCoordinateDualRepresentation O odd g (Finsupp.single a.2.2 1)))=_
  have ht := finite_tensor_image_transform gradedMonomialTrilinear C
    (freeCoordinateDualRepresentation E even g).toLinearMap
    (freeCoordinateDualRepresentation O odd g).toLinearMap
    (freeCoordinateDualRepresentation O odd g).toLinearMap
  apply ht.trans
  apply congrArg (finiteTensorImage gradedMonomialTrilinear)
  funext b
  simp only [LinearEquiv.coe_coe,coordinate_dual_basis]
  change coefficientEvaluation C (even g⁻¹ (Pi.single b.1 1))
    (odd g⁻¹ (Pi.single b.2.1 1)) (odd g⁻¹ (Pi.single b.2.2 1))=C b
  rw [hC,coefficient_evaluation_basis]

end AASCKleinGordon.StructuralSM.GradedGauge
