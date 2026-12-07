import SSMPhysicalSmoothGaugeCoordinateDerivatives
import SSMRetainedActualGaugeInverseCurve

/-! Literal inverse-line and tangent orientation from actual smooth physical
group functions. All raw curve derivatives are supplied by proved consequences
of component smoothness, never by a received representation/tangent law. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon
open Matrix
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASCKleinGordon.StructuralSM.LocalLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualSmoothGaugeVelocity (p v : E) (g : SMGaugeFunctionAt p) (f : ChiralSpecies) :=
  explicitGaugeCurveVelocity (g.value p)
    (fderiv ℝ (colorFunction g.value) p v)
    (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v) f

theorem actual_smooth_inverse_chiral_coordinate_line
    (p v : E) (g : SMGaugeFunctionAt p) (f : ChiralSpecies) (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f
      (g.value (actualGaugeCoordinateLine p v t))⁻¹ i j)
      ((actualSmoothGaugeVelocity p v g f)ᴴ i j) 0 := by
  have h := actual_inverse_gauge_curve_matrix_derivative
    (fun t => g.value (actualGaugeCoordinateLine p v t)) 0
    (fderiv ℝ (colorFunction g.value) p v)
    (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v)
    (actual_smooth_color_entry_line p v g)
    (actual_smooth_weak_entry_line p v g)
    (actual_smooth_phase_entry_line p v g) f i j
  simpa only [actualSmoothGaugeVelocity, actualGaugeCoordinateLine, zero_smul, add_zero] using h

theorem actual_smooth_coordinate_unitary_tangent
    (p v : E) (g : SMGaugeFunctionAt p) (f : ChiralSpecies) :
    (actualSmoothGaugeVelocity p v g f)ᴴ * actualChiralCoordinateMatrix f (g.value p) +
      (actualChiralCoordinateMatrix f (g.value p))ᴴ * actualSmoothGaugeVelocity p v g f = 0 := by
  have h := actual_coordinate_curve_unitary_tangent
    (fun t => g.value (actualGaugeCoordinateLine p v t)) 0
    (fderiv ℝ (colorFunction g.value) p v)
    (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v)
    (actual_smooth_color_entry_line p v g)
    (actual_smooth_weak_entry_line p v g)
    (actual_smooth_phase_entry_line p v g) f
  simpa only [actualSmoothGaugeVelocity, actualGaugeCoordinateLine, zero_smul, add_zero] using h

theorem actual_smooth_inverse_identity_coordinate_line
    (p v : E) (g : SMGaugeFunctionAt p) (at_identity : g.value p = 1)
    (f : ChiralSpecies) (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f
      (g.value (actualGaugeCoordinateLine p v t))⁻¹ i j)
      (-actualSmoothGaugeVelocity p v g f i j) 0 := by
  have h := actual_inverse_gauge_curve_identity_derivative
    (fun t => g.value (actualGaugeCoordinateLine p v t)) 0
    (fderiv ℝ (colorFunction g.value) p v)
    (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v)
    (actual_smooth_color_entry_line p v g)
    (actual_smooth_weak_entry_line p v g)
    (actual_smooth_phase_entry_line p v g)
    (by simpa only [actualGaugeCoordinateLine, zero_smul, add_zero] using at_identity) f i j
  simpa only [actualSmoothGaugeVelocity, actualGaugeCoordinateLine, zero_smul, add_zero] using h

theorem actual_smooth_identity_generator_hermitian
    (p v : E) (g : SMGaugeFunctionAt p) (at_identity : g.value p = 1) (f : ChiralSpecies) :
    Matrix.IsHermitian ((-Complex.I) • actualSmoothGaugeVelocity p v g f) := by
  have h := actual_identity_generator_hermitian
    (fun t => g.value (actualGaugeCoordinateLine p v t)) 0
    (fderiv ℝ (colorFunction g.value) p v)
    (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v)
    (actual_smooth_color_entry_line p v g)
    (actual_smooth_weak_entry_line p v g)
    (actual_smooth_phase_entry_line p v g)
    (by simpa only [actualGaugeCoordinateLine, zero_smul, add_zero] using at_identity) f
  simpa only [actualIdentityHermitianGenerator, actualSmoothGaugeVelocity,
    actualGaugeCoordinateLine, zero_smul, add_zero] using h

end AASCKleinGordon.StructuralSM.PhysicalConnection
