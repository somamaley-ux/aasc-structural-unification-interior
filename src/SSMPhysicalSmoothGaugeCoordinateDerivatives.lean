import SSMPhysicalSMFunctionJets
import SSMPhysicalDeterminantFunctionDerivative
import SSMRetainedActualGaugeCurveDerivatives

/-! Canonical chiral representation derivatives from an actual C2 physical
group function. Raw entry derivatives follow by composing its Frechet
derivative with the actual coordinate line and entry CLMs. No representation
derivative or d-rho compatibility certificate is received. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.Operator
namespace AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open AASCKleinGordon.StructuralSM.LocalLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualGaugeCoordinateLine (p v : E) (t : ℝ) : E := p + t • v

theorem actual_coordinate_line_derivative (p v : E) :
    HasDerivAt (actualGaugeCoordinateLine p v) v 0 := by
  change HasDerivAt (fun t : ℝ => p + t • v) v 0
  simpa only [one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p

theorem actual_smooth_color_entry_line (p v : E) (g : SMGaugeFunctionAt p)
    (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => (g.value (actualGaugeCoordinateLine p v t)).1.val i j)
      ((fderiv ℝ (colorFunction g.value) p v) i j) 0 := by
  have matrixLine := (g.colorSmooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (actual_coordinate_line_derivative p v) (by simp [actualGaugeCoordinateLine])
  have entry := (matrixEntryRealCLM i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) matrixLine
  exact entry

theorem actual_smooth_weak_entry_line (p v : E) (g : SMGaugeFunctionAt p)
    (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (g.value (actualGaugeCoordinateLine p v t)).2.1.val i j)
      ((fderiv ℝ (weakFunction g.value) p v) i j) 0 := by
  have matrixLine := (g.weakSmooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (actual_coordinate_line_derivative p v) (by simp [actualGaugeCoordinateLine])
  have entry := (matrixEntryRealCLM i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) matrixLine
  exact entry

theorem actual_smooth_phase_entry_line (p v : E) (g : SMGaugeFunctionAt p) :
    HasDerivAt (fun t : ℝ => ((g.value (actualGaugeCoordinateLine p v t)).2.2 : ℂ))
      (fderiv ℝ (abelianFunction g.value) p v) 0 := by
  exact (g.abelianSmooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (actual_coordinate_line_derivative p v) (by simp [actualGaugeCoordinateLine])

theorem actual_smooth_canonical_chiral_coordinate_line
    (p v : E) (g : SMGaugeFunctionAt p)
    (f : ChiralSpecies) (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f
      (g.value (actualGaugeCoordinateLine p v t)) i j)
      (explicitGaugeCurveVelocity (g.value p)
        (fderiv ℝ (colorFunction g.value) p v)
        (fderiv ℝ (weakFunction g.value) p v)
        (fderiv ℝ (abelianFunction g.value) p v) f i j) 0 := by
  have result := actual_full_gauge_curve_derivative
    (fun t => g.value (actualGaugeCoordinateLine p v t)) 0
    (fderiv ℝ (colorFunction g.value) p v)
    (fderiv ℝ (weakFunction g.value) p v)
    (fderiv ℝ (abelianFunction g.value) p v)
    (actual_smooth_color_entry_line p v g)
    (actual_smooth_weak_entry_line p v g)
    (actual_smooth_phase_entry_line p v g) f i j
  simpa only [actualGaugeCoordinateLine, zero_smul, add_zero] using result

end AASCKleinGordon.StructuralSM.PhysicalConnection
