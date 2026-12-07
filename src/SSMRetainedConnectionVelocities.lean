import SSMRetainedConnectionLieImage

/-! Weighted forms of the actual five representation velocities. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw
open scoped Kronecker

theorem actual_quark_velocity_weighted_tensor (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    explicitGaugeCurveVelocity g dC dW dz .quarkDoublet =
      dz • (tensorColorWeakUnitary g : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) +
      (g.2.2:ℂ) • (dC ⊗ₖ g.2.1.val + g.1.val ⊗ₖ dW) := by
  rw [tensor_color_weak_unitary_value]
  ext i j
  simp only [explicitGaugeCurveVelocity,Matrix.add_apply,Matrix.smul_apply,
    Matrix.kroneckerMap_apply,smul_eq_mul]
  ring

theorem actual_up_velocity_weighted_conjugate (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    explicitGaugeCurveVelocity g dC dW dz .upConjugate =
      characterVelocity (-4) (g.2.2:ℂ) dz •
        (conjugateColorUnitary g : Matrix (Fin 3) (Fin 3) ℂ) +
      (g.2.2:ℂ)^(-4:ℤ) • dC.map star := by
  rw [conjugate_color_unitary_value]
  rfl

theorem actual_down_velocity_weighted_conjugate (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    explicitGaugeCurveVelocity g dC dW dz .downConjugate =
      characterVelocity 2 (g.2.2:ℂ) dz •
        (conjugateColorUnitary g : Matrix (Fin 3) (Fin 3) ℂ) +
      (g.2.2:ℂ)^(2:ℤ) • dC.map star := by
  rw [conjugate_color_unitary_value]
  rfl

theorem actual_lepton_velocity_weighted_weak (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    explicitGaugeCurveVelocity g dC dW dz .leptonDoublet =
      characterVelocity (-3) (g.2.2:ℂ) dz • g.2.1.val +
      (g.2.2:ℂ)^(-3:ℤ) • dW := by rfl

theorem actual_charged_matrix_weighted_trivial (g : SMGroup) :
    actualChiralCoordinateMatrix .chargedConjugate g =
      (g.2.2:ℂ)^(6:ℤ) • (1:Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  rw [actual_charged_full_coordinate_matrix]
  simp [Matrix.smul_apply]

theorem actual_charged_velocity_weighted_trivial (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    explicitGaugeCurveVelocity g dC dW dz .chargedConjugate =
      characterVelocity 6 (g.2.2:ℂ) dz • (1:Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  simp [explicitGaugeCurveVelocity,Matrix.smul_apply]

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
