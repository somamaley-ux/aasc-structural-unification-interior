import SSMPhysicalSMConnectionGraph
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Computed gauge-invariant quadratic curvature readouts. The metric
coefficients are actual operands; no action normalization or Euler equation is
asserted here. Their same-EH source instantiation is a separate receiving map. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem actual_curvature_trace_pair (G : FrameJet (Fin 4) (Matrix N N ℂ))
    (A : ConnectionJet (Fin 4) (Matrix N N ℂ)) (i j k l : Fin 4) :
    Matrix.trace (curvature (transformConnection G A) i j *
      curvature (transformConnection G A) k l) =
      Matrix.trace (curvature A i j * curvature A k l) := by
  rw [actual_curvature_change_of_frame, actual_curvature_change_of_frame]
  have product : (G.frame : Matrix N N ℂ) * curvature A i j *
      ((G.frame⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
      ((G.frame : Matrix N N ℂ) * curvature A k l *
        ((G.frame⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) =
      (G.frame : Matrix N N ℂ) * (curvature A i j * curvature A k l) *
        ((G.frame⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [product, Matrix.trace_units_conj]

def traceQuadratic (metricInverse : Matrix (Fin 4) (Fin 4) ℝ)
    (A : ConnectionJet (Fin 4) (Matrix N N ℂ)) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    metricInverse i k * metricInverse j l *
      (Matrix.trace (curvature A i j * curvature A k l)).re

theorem actual_trace_quadratic_invariant (metricInverse : Matrix (Fin 4) (Fin 4) ℝ)
    (G : FrameJet (Fin 4) (Matrix N N ℂ))
    (A : ConnectionJet (Fin 4) (Matrix N N ℂ)) :
    traceQuadratic metricInverse (transformConnection G A) = traceQuadratic metricInverse A := by
  unfold traceQuadratic
  simp_rw [actual_curvature_trace_pair]

def abelianQuadratic (metricInverse : Matrix (Fin 4) (Fin 4) ℝ)
    (A : ConnectionJet (Fin 4) ℂ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    metricInverse i k * metricInverse j l * (curvature A i j * curvature A k l).re

theorem actual_abelian_curvature_unchanged (G : FrameJet (Fin 4) ℂ)
    (A : ConnectionJet (Fin 4) ℂ) (i j : Fin 4) :
    curvature (transformConnection G A) i j = curvature A i j := by
  rw [actual_curvature_change_of_frame]
  rw [mul_comm (G.frame : ℂ), mul_assoc, Units.mul_inv, mul_one]

theorem actual_abelian_quadratic_invariant (metricInverse : Matrix (Fin 4) (Fin 4) ℝ)
    (G : FrameJet (Fin 4) ℂ) (A : ConnectionJet (Fin 4) ℂ) :
    abelianQuadratic metricInverse (transformConnection G A) = abelianQuadratic metricInverse A := by
  unfold abelianQuadratic
  simp_rw [actual_abelian_curvature_unchanged]

def smQuadraticReadout (weights : Fin 3 → ℝ)
    (metricInverse : Matrix (Fin 4) (Fin 4) ℝ) (A : SMConnectionJet) : ℝ :=
  weights 0 * traceQuadratic metricInverse A.color +
    weights 1 * traceQuadratic metricInverse A.weak +
    weights 2 * abelianQuadratic metricInverse A.abelian

theorem actual_sm_quadratic_readout_invariant (weights : Fin 3 → ℝ)
    (metricInverse : Matrix (Fin 4) (Fin 4) ℝ) (G : SMFrameJet) (A : SMConnectionJet) :
    smQuadraticReadout weights metricInverse (transformSMConnection G A) =
      smQuadraticReadout weights metricInverse A := by
  unfold smQuadraticReadout transformSMConnection
  rw [actual_trace_quadratic_invariant, actual_trace_quadratic_invariant,
    actual_abelian_quadratic_invariant]

end AASCKleinGordon.StructuralSM.PhysicalConnection
