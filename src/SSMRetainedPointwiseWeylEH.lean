import SSMRetainedFlatWeylEH
import LorentzFrameContractions

/-! Pointwise Weyl matrices constructed from an ACTUAL admitted EH operand.
The existing Lorentz-frame existence theorem supplies the pointwise frame.
No smooth spin frame, spin connection, frame uniqueness or PDE is concluded. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.FlatWeyl
open Matrix AASCSemanticExhaustion AASCMetricConstruction
open scoped BigOperators

def transportedBarSigma (A : Tensor2) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 4, (A a μ : ℂ) • barSigma a

def transportedCompanionSigma (A : Tensor2) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 4, (A a μ : ℂ) • companionSigma a

theorem transported_bar_sigma_hermitian (A : Tensor2) (μ : Fin 4) :
    star (transportedBarSigma A μ) = transportedBarSigma A μ := by
  simp [transportedBarSigma,bar_sigma_hermitian]

theorem transported_companion_sigma_hermitian (A : Tensor2) (μ : Fin 4) :
    star (transportedCompanionSigma A μ) = transportedCompanionSigma A μ := by
  simp [transportedCompanionSigma,companion_sigma_hermitian]

theorem actual_transported_clifford (A : Tensor2) (μ ν : Fin 4) :
    transportedBarSigma A μ * transportedCompanionSigma A ν +
      transportedBarSigma A ν * transportedCompanionSigma A μ =
        ((2 * (A.transpose * metric * A) μ ν : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transportedBarSigma,transportedCompanionSigma,barSigma,companionSigma,
      metric,Matrix.diagonal,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_succ,Matrix.one_apply,Complex.I_sq] <;>
    ring_nf <;> simp [Complex.I_sq]
  all_goals ring

def admittedEHPointFrame {Ω : TopologicalSpace.Opens CoordinatePoint}
    (H : MetricSourceProbe Ω) (inside : H ∈ wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) : CoordinatePoint ≃L[ℝ] CoordinatePoint :=
  Classical.choose (original_eh_act_metric_frame H inside p)

theorem admitted_eh_point_frame_receipt {Ω : TopologicalSpace.Opens CoordinatePoint}
    (H : MetricSourceProbe Ω) (inside : H ∈ wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) :
    LorentzFrameAt (originalEHActMetric H) p (admittedEHPointFrame H inside p) :=
  Classical.choose_spec (original_eh_act_metric_frame H inside p)

def admittedEHBarSigma {Ω : TopologicalSpace.Opens CoordinatePoint}
    (H : MetricSourceProbe Ω) (inside : H ∈ wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) :=
  transportedBarSigma (coordinateFrameMatrix (admittedEHPointFrame H inside p)).transpose

def admittedEHCompanionSigma {Ω : TopologicalSpace.Opens CoordinatePoint}
    (H : MetricSourceProbe Ω) (inside : H ∈ wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) :=
  transportedCompanionSigma (coordinateFrameMatrix (admittedEHPointFrame H inside p)).transpose

theorem actual_admitted_eh_clifford {Ω : TopologicalSpace.Opens CoordinatePoint}
    (H : MetricSourceProbe Ω) (inside : H ∈ wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) (μ ν : Fin 4) :
    admittedEHBarSigma H inside p μ * admittedEHCompanionSigma H inside p ν +
      admittedEHBarSigma H inside p ν * admittedEHCompanionSigma H inside p μ =
        ((2 * (originalEHActMetric H p)⁻¹ μ ν : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [lorentz_frame_inverse_metric_recovery (originalEHActMetric H) p
    (admittedEHPointFrame H inside p) (admitted_eh_point_frame_receipt H inside p)]
  simpa only [admittedEHBarSigma,admittedEHCompanionSigma,Matrix.transpose_transpose] using
    actual_transported_clifford
      (coordinateFrameMatrix (admittedEHPointFrame H inside p)).transpose μ ν

theorem actual_admitted_eh_weyl_hermitian {Ω : TopologicalSpace.Opens CoordinatePoint}
    (H : MetricSourceProbe Ω) (inside : H ∈ wickOriginalMetricNeighborhood Ω)
    (p : CoordinatePoint) (μ : Fin 4) :
    star (admittedEHBarSigma H inside p μ) = admittedEHBarSigma H inside p μ ∧
      star (admittedEHCompanionSigma H inside p μ) = admittedEHCompanionSigma H inside p μ :=
  ⟨transported_bar_sigma_hermitian _ _,transported_companion_sigma_hermitian _ _⟩

end AASCKleinGordon.StructuralSM.RetainedSource.FlatWeyl
