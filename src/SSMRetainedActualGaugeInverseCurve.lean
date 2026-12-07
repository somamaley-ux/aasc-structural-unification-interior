import SSMRetainedActualGaugeCurveTangent
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The literal inverse group curve receives its derivative by the proved
adjoint identity. This fixes the physical/pullback derivative orientation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

theorem actual_inverse_gauge_curve_matrix_derivative
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (f : ChiralSpecies) (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun u => actualChiralCoordinateMatrix f (g u)⁻¹ i j)
      ((explicitGaugeCurveVelocity (g t) dC dW dz f)ᴴ i j) t := by
  simp_rw [actual_coordinate_matrix_inverse_adjoint,Matrix.conjTranspose_apply]
  exact (actual_full_gauge_curve_derivative g t dC dW dz hC hW hz f j i).star

theorem actual_inverse_gauge_curve_identity_derivative
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (at_identity : g t = 1) (f : ChiralSpecies) (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun u => actualChiralCoordinateMatrix f (g u)⁻¹ i j)
      (-explicitGaugeCurveVelocity (g t) dC dW dz f i j) t := by
  have h := actual_inverse_gauge_curve_matrix_derivative g t dC dW dz hC hW hz f i j
  rw [actual_coordinate_curve_identity_skew g t dC dW dz hC hW hz at_identity f] at h
  exact h

def actualIdentityHermitianGenerator (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (f : ChiralSpecies) : Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ :=
  (-Complex.I) • explicitGaugeCurveVelocity g dC dW dz f

theorem actual_identity_generator_hermitian
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (at_identity : g t = 1) (f : ChiralSpecies) :
    Matrix.IsHermitian (actualIdentityHermitianGenerator (g t) dC dW dz f) := by
  unfold actualIdentityHermitianGenerator Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,
    actual_coordinate_curve_identity_skew g t dC dW dz hC hW hz at_identity f]
  simp

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
