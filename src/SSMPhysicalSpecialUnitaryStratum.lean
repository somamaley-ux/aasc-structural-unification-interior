import SSMPhysicalDeterminantFunctionDerivative
import SSMPhysicalUnitaryConnectionStratum
import SSMPhysicalSMFunctionJets

/-! The physical special-unitary tangent and connection-value strata are
derived from actual differentiable group functions. In particular traceless
logarithmic derivatives are not included as desired frame-jet premises. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {N E : Type*} [Fintype N] [DecidableEq N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_special_linear_transformed_potential_trace
    (g : E → Matrix N N ℂ) (p v : E) (u : (Matrix N N ℂ)ˣ)
    (hu : g p = u) (dg : DifferentiableAt ℝ g p)
    (detOne : ∀ x, (g x).det = 1) (A : Matrix N N ℂ)
    (traceless : Matrix.trace A = 0) :
    Matrix.trace ((u : Matrix N N ℂ) * A *
        ((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) -
      fderiv ℝ g p v * ((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) = 0 := by
  have tangent := actual_determinant_one_function_trace_tangent g p u hu dg detOne v
  rw [Matrix.trace_sub, Matrix.trace_units_conj, Matrix.trace_mul_comm]
  rw [traceless, tangent, sub_self]

theorem actual_color_function_trace_tangent (p v : E) (g : SMGaugeFunctionAt p) :
    Matrix.trace ((((colorUnit (g.value p))⁻¹ : ColorMatrixˣ) : ColorMatrix) *
      fderiv ℝ (colorFunction g.value) p v) = 0 := by
  apply actual_determinant_one_function_trace_tangent
    (colorFunction g.value) p (colorUnit (g.value p)) rfl
    (g.colorSmooth.differentiableAt (by simp))
  exact fun x => (g.value x).1.prop.2

theorem actual_weak_function_trace_tangent (p v : E) (g : SMGaugeFunctionAt p) :
    Matrix.trace ((((weakUnit (g.value p))⁻¹ : WeakMatrixˣ) : WeakMatrix) *
      fderiv ℝ (weakFunction g.value) p v) = 0 := by
  apply actual_determinant_one_function_trace_tangent
    (weakFunction g.value) p (weakUnit (g.value p)) rfl
    (g.weakSmooth.differentiableAt (by simp))
  exact fun x => (g.value x).2.1.prop.2

theorem actual_color_transformed_potential_stratum (p v : E)
    (g : SMGaugeFunctionAt p) (A : ColorMatrix)
    (skew : star A = -A) (traceless : Matrix.trace A = 0) :
    let B := (colorUnit (g.value p) : ColorMatrix) * A *
        (((colorUnit (g.value p))⁻¹ : ColorMatrixˣ) : ColorMatrix) -
      fderiv ℝ (colorFunction g.value) p v *
        (((colorUnit (g.value p))⁻¹ : ColorMatrixˣ) : ColorMatrix)
    star B = -B ∧ Matrix.trace B = 0 := by
  constructor
  · exact actual_unitary_transformed_potential_skew (colorFunction g.value) p v
      (fun x => Unitary.coe_mul_star_self _)
      (g.colorSmooth.differentiableAt (by simp)) A skew
  · exact actual_special_linear_transformed_potential_trace
      (colorFunction g.value) p v (colorUnit (g.value p)) rfl
      (g.colorSmooth.differentiableAt (by simp)) (fun x => (g.value x).1.prop.2) A traceless

theorem actual_weak_transformed_potential_stratum (p v : E)
    (g : SMGaugeFunctionAt p) (A : WeakMatrix)
    (skew : star A = -A) (traceless : Matrix.trace A = 0) :
    let B := (weakUnit (g.value p) : WeakMatrix) * A *
        (((weakUnit (g.value p))⁻¹ : WeakMatrixˣ) : WeakMatrix) -
      fderiv ℝ (weakFunction g.value) p v *
        (((weakUnit (g.value p))⁻¹ : WeakMatrixˣ) : WeakMatrix)
    star B = -B ∧ Matrix.trace B = 0 := by
  constructor
  · exact actual_unitary_transformed_potential_skew (weakFunction g.value) p v
      (fun x => Unitary.coe_mul_star_self _)
      (g.weakSmooth.differentiableAt (by simp)) A skew
  · exact actual_special_linear_transformed_potential_trace
      (weakFunction g.value) p v (weakUnit (g.value p)) rfl
      (g.weakSmooth.differentiableAt (by simp)) (fun x => (g.value x).2.1.prop.2) A traceless

end AASCKleinGordon.StructuralSM.PhysicalConnection
