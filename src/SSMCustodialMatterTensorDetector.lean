import SSMCustodialMatterWeightedDetector

/-! Actual finite nilpotent readout of the complete even/exterior tensor
law. Covariance is proved on generators, never received as a reader square. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge ChargedPolynomial
open scoped TensorProduct
universe u v
variable {E : Type u} {O : Type v}

def weightedTensorRead (H : E → ℂ) (x y : O → ℂ) :
    (MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) →ₗ[ℂ] ℂ :=
  TensorProduct.lift {
    toFun := fun p => {
      toFun := fun z => MvPolynomial.aeval H p * weightedDetector x y z 3 0
      map_add' := by intros; simp [map_add,mul_add]
      map_smul' := by intros; simp [map_smul,smul_eq_mul,mul_left_comm] }
    map_add' := by intros; ext z; simp [map_add,add_mul]
    map_smul' := by intros; ext z; simp [map_smul,smul_eq_mul,mul_assoc] }

theorem actual_weighted_tensor_read (H : E → ℂ) (x y : O → ℂ)
    (p : MvPolynomial E ℂ) (z : ExteriorAlgebra ℂ (O →₀ ℂ)) :
    weightedTensorRead H x y (p ⊗ₜ[ℂ] z)=MvPolynomial.aeval H p*weightedDetector x y z 3 0 := rfl

theorem actual_polynomial_linear_evaluation (H : E → ℂ) (a : E →₀ ℂ) :
    MvPolynomial.aeval H (polynomialLinear a)=weightedProfile H a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [polynomialLinear,weightedProfile]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single k r => simp [polynomialLinear,weightedProfile]

variable [Fintype E] [Fintype O]

theorem actual_even_dual_evaluation {G : Type*} [Group G]
    (rho : G →* ((E → ℂ) ≃ₗ[ℂ] (E → ℂ))) (g : G) (H : E → ℂ)
    (p : MvPolynomial E ℂ) :
    MvPolynomial.aeval H (polynomialAut (freeCoordinateDualRepresentation E rho g) p)=
      MvPolynomial.aeval (rho g⁻¹ H) p := by
  have h : (MvPolynomial.aeval H).comp
      (polynomialAut (freeCoordinateDualRepresentation E rho g)).toAlgHom=
        MvPolynomial.aeval (rho g⁻¹ H) := by
    apply MvPolynomial.algHom_ext
    intro k
    change MvPolynomial.aeval H
      (polynomialMap (freeCoordinateDualRepresentation E rho g).toLinearMap (MvPolynomial.X k))=_
    rw [polynomial_map_X,actual_polynomial_linear_evaluation]
    simpa [weightedProfile] using
      (actual_weighted_dual_pairing rho g H (Finsupp.single k 1))
  exact DFunLike.congr_fun h p

theorem actual_whole_tensor_read_covariance {G : Type*} [Group G]
    (even : G →* ((E → ℂ) ≃ₗ[ℂ] (E → ℂ)))
    (oddRep : G →* ((O → ℂ) ≃ₗ[ℂ] (O → ℂ)))
    (g : G) (H : E → ℂ) (x y : O → ℂ)
    (z : MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)) :
    weightedTensorRead H x y
      (wholeAlgebraAction (freeCoordinateDualRepresentation E even) (freeCoordinateDualRepresentation O oddRep) g z)=
        weightedTensorRead (even g⁻¹ H) (oddRep g⁻¹ x) (oddRep g⁻¹ y) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul p z =>
    change weightedTensorRead H x y
      (polynomialAut (freeCoordinateDualRepresentation E even g) p ⊗ₜ[ℂ]
        exteriorAut (freeCoordinateDualRepresentation O oddRep g) z)=_
    rw [actual_weighted_tensor_read,actual_weighted_tensor_read,
      actual_even_dual_evaluation,actual_weighted_exterior_covariance]

end AASCKleinGordon.StructuralSM.CustodialMatter
