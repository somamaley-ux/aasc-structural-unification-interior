import SSMPhysicalUnitaryFunctionTangents
import Mathlib.Tactic.Abel

/-! Skew-adjoint connection values remain skew-adjoint under actual unitary
gauge functions. The logarithmic derivative equation is proved by
differentiating the pointwise unitary law, not supplied as a formation field. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedRing R] [NormedAlgebra ℝ R] [StarRing R]
  [StarModule ℝ R] [ContinuousStar R]

theorem actual_unitary_logarithmic_derivative_skew (g : E → R) (p v : E)
    (unitary : ∀ x, g x * star (g x) = 1) (dg : DifferentiableAt ℝ g p) :
    star (fderiv ℝ g p v * star (g p)) = -(fderiv ℝ g p v * star (g p)) := by
  have tangent := actual_unitary_right_tangent g p unitary dg v
  simp only [star_mul, star_star]
  exact (add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using tangent))

theorem actual_unitary_transformed_potential_skew (g : E → R) (p v : E)
    (unitary : ∀ x, g x * star (g x) = 1) (dg : DifferentiableAt ℝ g p)
    (A : R) (skew : star A = -A) :
    star (g p * A * star (g p) - fderiv ℝ g p v * star (g p)) =
      -(g p * A * star (g p) - fderiv ℝ g p v * star (g p)) := by
  have logSkew := actual_unitary_logarithmic_derivative_skew g p v unitary dg
  have conjugateSkew : star (g p * A * star (g p)) = -(g p * A * star (g p)) := by
    simp only [star_mul, star_star, skew, mul_neg, neg_mul, mul_assoc]
  rw [star_sub, conjugateSkew, logSkew]
  abel

end AASCKleinGordon.StructuralSM.PhysicalConnection
