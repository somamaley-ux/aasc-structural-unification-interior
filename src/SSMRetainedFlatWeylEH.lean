import SRCommonFlatGeometry
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Concrete inertial Weyl matrices at the SAME admitted zero EH operand.
The companion carries the explicit (-+++) Clifford sign. This is a pointwise
finite-spin-chart identity, not a global curved spin frame or Dirac PDE. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.FlatWeyl
open Matrix AASCSemanticExhaustion AASCMetricConstruction
open AASCKleinGordon.CanonicalLicensing.SRIntegration

def barSigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0,-1;-1,0], !![0,Complex.I;-Complex.I,0], !![-1,0;0,1]]

def companionSigma (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if μ = 0 then -1 else barSigma μ

theorem bar_sigma_hermitian (μ : Fin 4) : star (barSigma μ) = barSigma μ := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [barSigma]

theorem companion_sigma_hermitian (μ : Fin 4) :
    star (companionSigma μ) = companionSigma μ := by
  by_cases zero : μ = 0
  · simp [companionSigma,zero]
  · simpa [companionSigma,zero] using bar_sigma_hermitian μ

theorem actual_flat_clifford (μ ν : Fin 4) :
    barSigma μ * companionSigma ν + barSigma ν * companionSigma μ =
      ((2 * metric μ ν : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    norm_num [barSigma,companionSigma,metric,Matrix.diagonal,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply,Complex.I_sq]

theorem actual_zero_eh_clifford {Ω : TopologicalSpace.Opens CoordinatePoint}
    (p : CoordinatePoint) (μ ν : Fin 4) :
    barSigma μ * companionSigma ν + barSigma ν * companionSigma μ =
      ((2 * originalEHActMetric (0 : MetricSourceProbe Ω) p μ ν : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sr_zero_operand_is_same_flat_metric,original_eh_native_flat_value]
  exact actual_flat_clifford μ ν

theorem actual_flat_eh_clifford (p : CoordinatePoint) (μ ν : Fin 4) :
    barSigma μ * companionSigma ν + barSigma ν * companionSigma μ =
      ((2 * wickNativeFlatMetric p μ ν : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [original_eh_native_flat_value]
  exact actual_flat_clifford μ ν

end AASCKleinGordon.StructuralSM.RetainedSource.FlatWeyl
