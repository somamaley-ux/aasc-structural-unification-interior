import SSMRetainedActualGaugeTori
import SSMRetainedQuarkCoordinateActions
import SSMRetainedChiralKineticForm

/-! Coordinate derivatives of ACTUAL retained representations along actual
group curves. Infinitesimal matrices are outputs, not assigned d-rho data.
This is finite internal representation calculus, not a current/Ward theorem.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw
open scoped Kronecker

theorem actual_pure_character_coordinate (f : ChiralSpecies) (t : ℝ)
    (x : ChiralGaugeCarrier f) (k : ChiralGaugeIndex f) :
    chiralGaugeCoordinates f (chiralGaugeRepresentation f (1,1,phase t) x) k =
      (phase t : ℂ)^hypercharge f * chiralGaugeCoordinates f x k := by
  rw [actual_pure_hypercharge_on_each_chiral,map_smul]
  rfl

theorem actual_hypercharge_representation_derivative (f : ChiralSpecies)
    (x : ChiralGaugeCarrier f) (k : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => chiralGaugeCoordinates f
      (chiralGaugeRepresentation f (1,1,phase t) x) k)
      (((hypercharge f : ℂ)*Complex.I) * chiralGaugeCoordinates f x k) 0 := by
  simp_rw [actual_pure_character_coordinate]
  exact (actual_integer_character_derivative (hypercharge f)).mul_const _

theorem actual_color_fundamental_derivative (x : Color) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => specialLinearAction 3 (colorTorus t) x i)
      (((colorWeights i : ℂ)*Complex.I) * x i) 0 := by
  have expression (t : ℝ) : specialLinearAction 3 (colorTorus t) x i =
      phaseValue (t*colorWeights i) * x i := by
    rw [actual_color_matrix_action]
    exact Matrix.mulVec_diagonal _ _ _
  simp_rw [expression]
  exact (actual_weighted_phase_derivative (colorWeights i)).mul_const _

theorem actual_weak_fundamental_derivative (x : Doublet) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => specialLinearAction 2 (weakTorus t) x i)
      (((weakWeights i : ℂ)*Complex.I) * x i) 0 := by
  have expression (t : ℝ) : specialLinearAction 2 (weakTorus t) x i =
      phaseValue (t*weakWeights i) * x i := by
    rw [actual_weak_matrix_action]
    exact Matrix.mulVec_diagonal _ _ _
  simp_rw [expression]
  exact (actual_weighted_phase_derivative (weakWeights i)).mul_const _

theorem actual_quark_color_torus_coordinate (t : ℝ) (x : ActualGauge.Quark)
    (i : Fin 3) (a : Fin 2) :
    quarkCoordinates (smQuark (colorTorus t,1,1) x) (i,a) =
      phaseValue (t*colorWeights i) * quarkCoordinates x (i,a) := by
  rw [actual_quark_color_coordinates]
  simp [colorTorus,diagonalTorusMatrix,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.diagonal,Matrix.one_apply,mul_ite,ite_mul]

theorem actual_quark_weak_torus_coordinate (t : ℝ) (x : ActualGauge.Quark)
    (i : Fin 3) (a : Fin 2) :
    quarkCoordinates (smQuark (1,weakTorus t,1) x) (i,a) =
      phaseValue (t*weakWeights a) * quarkCoordinates x (i,a) := by
  rw [actual_quark_weak_coordinates]
  simp [weakTorus,diagonalTorusMatrix,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.diagonal,Matrix.one_apply,mul_ite,ite_mul]

theorem actual_quark_color_representation_derivative (x : ActualGauge.Quark)
    (i : Fin 3) (a : Fin 2) :
    HasDerivAt (fun t : ℝ => quarkCoordinates (smQuark (colorTorus t,1,1) x) (i,a))
      (((colorWeights i : ℂ)*Complex.I)*quarkCoordinates x (i,a)) 0 := by
  simp_rw [actual_quark_color_torus_coordinate]
  exact (actual_weighted_phase_derivative (colorWeights i)).mul_const _

theorem actual_quark_weak_representation_derivative (x : ActualGauge.Quark)
    (i : Fin 3) (a : Fin 2) :
    HasDerivAt (fun t : ℝ => quarkCoordinates (smQuark (1,weakTorus t,1) x) (i,a))
      (((weakWeights a : ℂ)*Complex.I)*quarkCoordinates x (i,a)) 0 := by
  simp_rw [actual_quark_weak_torus_coordinate]
  exact (actual_weighted_phase_derivative (weakWeights a)).mul_const _

theorem actual_color_torus_inverse_basis (t : ℝ) (i : Fin 3) :
    (specialLinearAction 3 (colorTorus t)).symm (Pi.single i 1) =
      phaseValue (-(t*colorWeights i)) • (Pi.single i (1:ℂ) : Color) := by
  apply (specialLinearAction 3 (colorTorus t)).injective
  rw [LinearEquiv.apply_symm_apply,map_smul]
  funext j
  by_cases same : j = i
  · subst j
    simpa [actual_color_matrix_action,colorTorus,diagonalTorusMatrix,smul_eq_mul] using
      (phase_mul_neg (-(t*colorWeights i))).symm
  · simp [actual_color_matrix_action,colorTorus,diagonalTorusMatrix,same]

theorem actual_up_color_torus_coordinate (t : ℝ) (x : ColorDual) (i : Fin 3) :
    dualCoordinates (Fin 3) (smUp (colorTorus t,1,1) x) i =
      phaseValue (-(t*colorWeights i)) * dualCoordinates (Fin 3) x i := by
  rw [dual_coordinates_apply,dual_coordinates_apply]
  change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-4 : ℤ)) : ℂ) *
    x ((specialLinearAction 3 (colorTorus t)).symm (Pi.single i 1)) = _
  rw [actual_color_torus_inverse_basis]
  simp [map_smul,smul_eq_mul]

theorem actual_down_color_torus_coordinate (t : ℝ) (x : ColorDual) (i : Fin 3) :
    dualCoordinates (Fin 3) (smDown (colorTorus t,1,1) x) i =
      phaseValue (-(t*colorWeights i)) * dualCoordinates (Fin 3) x i := by
  rw [dual_coordinates_apply,dual_coordinates_apply]
  change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (2 : ℤ)) : ℂ) *
    x ((specialLinearAction 3 (colorTorus t)).symm (Pi.single i 1)) = _
  rw [actual_color_torus_inverse_basis]
  simp [map_smul,smul_eq_mul]

theorem actual_up_color_representation_derivative (x : ColorDual) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => dualCoordinates (Fin 3) (smUp (colorTorus t,1,1) x) i)
      (((-colorWeights i : ℝ) : ℂ)*Complex.I * dualCoordinates (Fin 3) x i) 0 := by
  simp_rw [actual_up_color_torus_coordinate,show ∀ t : ℝ,-(t*colorWeights i)=t*(-colorWeights i) by intro t;ring]
  exact (actual_weighted_phase_derivative (-colorWeights i)).mul_const _

theorem actual_down_color_representation_derivative (x : ColorDual) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => dualCoordinates (Fin 3) (smDown (colorTorus t,1,1) x) i)
      (((-colorWeights i : ℝ) : ℂ)*Complex.I * dualCoordinates (Fin 3) x i) 0 := by
  simp_rw [actual_down_color_torus_coordinate,show ∀ t : ℝ,-(t*colorWeights i)=t*(-colorWeights i) by intro t;ring]
  exact (actual_weighted_phase_derivative (-colorWeights i)).mul_const _

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
