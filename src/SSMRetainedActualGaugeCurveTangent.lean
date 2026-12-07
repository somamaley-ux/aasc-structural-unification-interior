import SSMRetainedActualGaugeCurveDerivatives
import SSMRetainedActualGaugeMatrixUnitarity

/-! Tangent and Hermitian conventions derived by differentiating the actual
unitary chiral matrices. No skew tangent or Hermitian current is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

theorem actual_coordinate_curve_unitary_tangent
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (f : ChiralSpecies) :
    (explicitGaugeCurveVelocity (g t) dC dW dz f)ᴴ * actualChiralCoordinateMatrix f (g t) +
      (actualChiralCoordinateMatrix f (g t))ᴴ *
        explicitGaugeCurveVelocity (g t) dC dW dz f = 0 := by
  let M := fun u => actualChiralCoordinateMatrix f (g u)
  let V := explicitGaugeCurveVelocity (g t) dC dW dz f
  have hM (i j : ChiralGaugeIndex f) : HasDerivAt (fun u => M u i j) (V i j) t :=
    actual_full_gauge_curve_derivative g t dC dW dz hC hW hz f i j
  ext i j
  have hp : HasDerivAt (fun u => ∑ k,star (M u k i) * M u k j)
      (∑ k,(star (V k i) * M t k j + star (M t k i) * V k j)) t :=
    HasDerivAt.fun_sum (fun k _ => (hM k i).star.mul (hM k j))
  have hu (u : ℝ) : (∑ k,star (M u k i) * M u k j) =
      (1 : Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) i j := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using
      congrFun (congrFun (actual_coordinate_matrix_star_mul f (g u)) i) j
  simp_rw [hu] at hp
  have zero := hp.unique (hasDerivAt_const t
    ((1 : Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) i j))
  simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.zero_apply,← Finset.sum_add_distrib] using zero

theorem actual_coordinate_curve_identity_skew
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (at_identity : g t = 1) (f : ChiralSpecies) :
    (explicitGaugeCurveVelocity (g t) dC dW dz f)ᴴ =
      -explicitGaugeCurveVelocity (g t) dC dW dz f := by
  have h := actual_coordinate_curve_unitary_tangent g t dC dW dz hC hW hz f
  rw [at_identity,actual_coordinate_matrix_one] at h
  simpa [at_identity] using eq_neg_of_add_eq_zero_left (by simpa using h)

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
