import SSMRetainedActualGaugeTori

/-! Exact group inverse identifications for the actual negative-parameter
curves. This successor is disjoint from the three frozen derivative modules. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix

theorem actual_phase_negative_is_group_inverse (t : ℝ) : phase (-t) = (phase t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change phaseValue (-t) * phaseValue t = 1
  simpa using phase_mul_neg (-t)

theorem actual_weak_torus_negative_is_group_inverse (t : ℝ) :
    weakTorus (-t) = (weakTorus t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  ext i j
  by_cases same : i = j
  · subst j
    simpa [weakTorus,diagonalTorusMatrix,Matrix.mul_apply,Matrix.diagonal,
      Matrix.one_apply] using phase_mul_neg (-(t*weakWeights i))
  · simp [weakTorus,diagonalTorusMatrix,Matrix.mul_apply,Matrix.diagonal,
      same]

theorem actual_color_torus_negative_is_group_inverse (t : ℝ) :
    colorTorus (-t) = (colorTorus t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  ext i j
  by_cases same : i = j
  · subst j
    simpa [colorTorus,diagonalTorusMatrix,Matrix.mul_apply,Matrix.diagonal,
      Matrix.one_apply] using phase_mul_neg (-(t*colorWeights i))
  · simp [colorTorus,diagonalTorusMatrix,Matrix.mul_apply,Matrix.diagonal,
      same]

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
