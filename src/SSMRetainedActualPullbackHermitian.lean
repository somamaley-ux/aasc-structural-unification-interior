import SSMRetainedActualGaugeInverseCurve

/-! At an arbitrary point, the literal pullback correction VᴴM is skew.
Its physical minus-i multiple and the affine transform preserve Hermitian
potentials. The inverse derivative is not replaced by minus V away from 1. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
open Matrix GaugeTori ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

theorem skew_to_hermitian {n : Type} (B : Matrix n n ℂ) (hB : Bᴴ = -B) :
    Matrix.IsHermitian ((-Complex.I) • B) := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,hB]
  simp

theorem hermitian_conjugation {n : Type} [Fintype n]
    (R A : Matrix n n ℂ) (hA : Matrix.IsHermitian A) :
    Matrix.IsHermitian (R*A*Rᴴ) := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hA,mul_assoc]

theorem actual_pullback_correction_skew
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t) (f : ChiralSpecies) :
    ((explicitGaugeCurveVelocity (g t) dC dW dz f)ᴴ *
      actualChiralCoordinateMatrix f (g t))ᴴ =
    -((explicitGaugeCurveVelocity (g t) dC dW dz f)ᴴ *
      actualChiralCoordinateMatrix f (g t)) := by
  have tangent := actual_coordinate_curve_unitary_tangent g t dC dW dz hC hW hz f
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_right tangent

theorem actual_pullback_affine_hermitian
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t) (f : ChiralSpecies)
    (A : Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ)
    (hA : Matrix.IsHermitian A) :
    Matrix.IsHermitian
      (actualChiralCoordinateMatrix f (g t)⁻¹ * A * actualChiralCoordinateMatrix f (g t) +
       (-Complex.I) • ((explicitGaugeCurveVelocity (g t) dC dW dz f)ᴴ *
         actualChiralCoordinateMatrix f (g t))) := by
  have conjugated := hermitian_conjugation
    (actualChiralCoordinateMatrix f (g t)⁻¹) A hA
  rw [actual_coordinate_matrix_inverse_adjoint,
    Matrix.conjTranspose_conjTranspose] at conjugated
  rw [actual_coordinate_matrix_inverse_adjoint]
  exact conjugated.add (skew_to_hermitian _
    (actual_pullback_correction_skew g t dC dW dz hC hW hz f))

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeConnectionImage
