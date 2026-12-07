import SSMRetainedActualGaugeCoordinateMatrices
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Actual finite representation derivatives from the entries of a group-valued
curve. The analytic inputs concern only the raw color, weak and phase entries;
the representation derivative and its dual signs are proved outputs. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

def characterVelocity (q : ℤ) (z dz : ℂ) : ℂ := (q:ℂ) * z^(q-1) * dz

theorem actual_unitary_curve_character_derivative
    (z : ℝ → unitary ℂ) (dz : ℂ) (t : ℝ)
    (hz : HasDerivAt (fun u => (z u : ℂ)) dz t) (q : ℤ) :
    HasDerivAt (fun u => (z u : ℂ)^q)
      (characterVelocity q (z t) dz) t := by
  have hn : (z t : ℂ) ≠ 0 := Units.ne_zero (Unitary.toUnits (z t))
  exact (hasDerivAt_zpow q (z t : ℂ) (Or.inl hn)).comp t hz

def explicitGaugeCurveVelocity (g : SMGroup)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ) :
    (f : ChiralSpecies) → Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ
  | .quarkDoublet => fun i j =>
      (dz*g.1.val i.1 j.1 + (g.2.2:ℂ)*dC i.1 j.1) * g.2.1.val i.2 j.2 +
        ((g.2.2:ℂ)*g.1.val i.1 j.1) * dW i.2 j.2
  | .upConjugate => fun i j =>
      characterVelocity (-4) (g.2.2:ℂ) dz * star (g.1.val i j) +
        (g.2.2:ℂ)^(-4:ℤ) * star (dC i j)
  | .downConjugate => fun i j =>
      characterVelocity 2 (g.2.2:ℂ) dz * star (g.1.val i j) +
        (g.2.2:ℂ)^(2:ℤ) * star (dC i j)
  | .leptonDoublet => fun i j =>
      characterVelocity (-3) (g.2.2:ℂ) dz * g.2.1.val i j +
        (g.2.2:ℂ)^(-3:ℤ) * dW i j
  | .chargedConjugate => fun _ _ => characterVelocity 6 (g.2.2:ℂ) dz

theorem actual_full_gauge_curve_derivative
    (g : ℝ → SMGroup) (t : ℝ)
    (dC : Matrix (Fin 3) (Fin 3) ℂ) (dW : Matrix (Fin 2) (Fin 2) ℂ) (dz : ℂ)
    (hC : ∀ i j, HasDerivAt (fun u => (g u).1.val i j) (dC i j) t)
    (hW : ∀ i j, HasDerivAt (fun u => (g u).2.1.val i j) (dW i j) t)
    (hz : HasDerivAt (fun u => ((g u).2.2:ℂ)) dz t)
    (f : ChiralSpecies) (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun u => actualChiralCoordinateMatrix f (g u) i j)
      (explicitGaugeCurveVelocity (g t) dC dW dz f i j) t := by
  simp_rw [actual_full_gauge_coordinate_matrix]
  cases f with
  | quarkDoublet => exact (hz.mul (hC i.1 j.1)).mul (hW i.2 j.2)
  | upConjugate =>
      exact (actual_unitary_curve_character_derivative (fun u => (g u).2.2)
        dz t hz (-4)).mul (hC i j).star
  | downConjugate =>
      exact (actual_unitary_curve_character_derivative (fun u => (g u).2.2)
        dz t hz 2).mul (hC i j).star
  | leptonDoublet =>
      exact (actual_unitary_curve_character_derivative (fun u => (g u).2.2)
        dz t hz (-3)).mul (hW i j)
  | chargedConjugate =>
      exact actual_unitary_curve_character_derivative (fun u => (g u).2.2) dz t hz 6

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
