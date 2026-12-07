import SSMPhysicalCurvatureTraceReadout
import SSMRetainedHiggsCurrentReceiver
import SSMRetainedNeutralReceiverAction

/-! A genuine same-source EH operand supplies the metric, inverse and volume
of the declared-coefficient curvature readout. This is not a normalization
theorem for the full original Yang--Mills action, and no gauge law licenses
the original source backwards. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM.RetainedSource

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def metricCurvatureReadout (weights : Fin 3 → ℝ) (metricValue : NativeRealMatrix)
    (A : SMConnectionJet) : ℝ :=
  nativeRealClockVolume metricValue * smQuadraticReadout weights metricValue⁻¹ A

def sourceCurvatureReadout (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : SMConnectionJet) : ℝ :=
  metricCurvatureReadout law.gaugeCoefficient
    (currentMetric a s Ω n I (neutralToRaw a s Ω n I x) p) A

def receivedCurvatureReadout (law : LocalLaw.LocalLawParameters)
    (r : NeutralReceiver a s Ω n I law) (p : CoordinatePoint) (A : SMConnectionJet) : ℝ :=
  metricCurvatureReadout law.gaugeCoefficient
    (receiverCurrentMetric a s Ω n I law (receiverRaw a s Ω n I law r) p) A

theorem actual_curvature_readout_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : SMConnectionJet) :
    receivedCurvatureReadout a s Ω n I law (neutralPresent a s Ω n I law x) p A =
      sourceCurvatureReadout a s Ω n I law x p A := by
  unfold receivedCurvatureReadout
  rw [actual_neutral_raw_receiver_square]
  rfl

theorem actual_curvature_readout_same_eh_operand (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (A : SMConnectionJet) :
    sourceCurvatureReadout a s Ω n I law x p A =
      metricCurvatureReadout law.gaugeCoefficient (originalEHActMetric x.old.data.metric.val p) A := rfl

theorem actual_source_curvature_gauge_invariant (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (p : CoordinatePoint) (G : SMFrameJet) (A : SMConnectionJet) :
    sourceCurvatureReadout a s Ω n I law x p (transformSMConnection G A) =
      sourceCurvatureReadout a s Ω n I law x p A := by
  unfold sourceCurvatureReadout metricCurvatureReadout
  rw [actual_sm_quadratic_readout_invariant]

theorem actual_metric_change_recomputes_curvature_readout (law : LocalLaw.LocalLawParameters)
    (K : MetricSourceProbe Ω) (x y : NeutralSource a s Ω n I)
    (actual : neutralExecute a s Ω n I (.varyMetric K) x = some y)
    (p : CoordinatePoint) (A : SMConnectionJet) :
    sourceCurvatureReadout a s Ω n I law y p A =
      metricCurvatureReadout law.gaugeCoefficient
        (originalEHActMetric (x.old.data.metric.val + K) p) A := by
  unfold sourceCurvatureReadout
  rw [neutral_metric_operation_recomputes_same_operand a s Ω n I K x y actual]

end AASCKleinGordon.StructuralSM.PhysicalConnection
