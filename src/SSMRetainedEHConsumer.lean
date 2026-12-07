import SSMRetainedSourceObservations

/-! Actual old EH consumers of the complete structural source receiver.
The actual old preparation and admitted metric operand are retained through
the old network and joint receivers. A metric operation recomputes this same
EH consumer; it does not replace the operand by a flat clock metric. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def receiverOldJoint (law : LocalLaw.LocalLawParameters) (i : Fin (n+1))
    (r : SourceReceiver a s Ω n I law) : JointReceiver a s Ω :=
  networkToOldPhysical a s Ω n i (oldReceiver a s Ω n I law r)

theorem actual_old_joint_receiver_square (law : LocalLaw.LocalLawParameters)
    (i : Fin (n+1)) (x : RawDiagramSource a s Ω n I) :
    receiverOldJoint a s Ω n I law i (present a s Ω n I law x) =
      presentJointOriginal a s Ω (networkRawJoint a s Ω n x.old i) := rfl

def receiverEH (law : LocalLaw.LocalLawParameters) (κ Λ : ℝ) (coupling : κ ≠ 0)
    (i : Fin (n+1)) (r : SourceReceiver a s Ω n I law) :=
  jointToLicensedMetric a s Ω κ Λ coupling (receiverOldJoint a s Ω n I law i r)

theorem actual_eh_original_preparation_square (law : LocalLaw.LocalLawParameters)
    (κ Λ : ℝ) (coupling : κ ≠ 0) (i : Fin (n+1))
    (x : RawDiagramSource a s Ω n I) :
    receiverEH a s Ω n I law κ Λ coupling i (present a s Ω n I law x) =
      scalarToLicensedMetric a s Ω κ Λ coupling x.old.data.scalar x.old.data.metric := rfl

theorem actual_eh_metric_operand_square (law : LocalLaw.LocalLawParameters)
    (κ Λ : ℝ) (coupling : κ ≠ 0) (i : Fin (n+1))
    (x : RawDiagramSource a s Ω n I) :
    restrictedEHMetric a s Ω (licensedEHResponse a s Ω
      (receiverEH a s Ω n I law κ Λ coupling i (present a s Ω n I law x))) =
      currentMetric a s Ω n I x :=
  joint_to_eh_metric_operand_square a s Ω κ Λ coupling (networkRawJoint a s Ω n x.old i)

theorem every_successful_metric_operation_recomputes_eh (law : LocalLaw.LocalLawParameters)
    (κ Λ : ℝ) (coupling : κ ≠ 0) (i : Fin (n+1)) (K : MetricSourceProbe Ω)
    (x y : RawDiagramSource a s Ω n I)
    (success : execute a s Ω n I (.varyMetric K) x = some y) :
    restrictedEHMetric a s Ω (licensedEHResponse a s Ω
      (receiverEH a s Ω n I law κ Λ coupling i (present a s Ω n I law y))) =
      originalEHActMetric (x.old.data.metric.val + K) := by
  rw [actual_eh_metric_operand_square]
  exact metric_operation_recomputes_actual_metric a s Ω n I K x y success

theorem failed_metric_operation_is_visible (law : LocalLaw.LocalLawParameters)
    (K : MetricSourceProbe Ω) (x : RawDiagramSource a s Ω n I)
    (outside : x.old.data.metric.val + K ∉ wickOriginalMetricNeighborhood Ω) :
    receiverOperation a s Ω n I law (.varyMetric K) (present a s Ω n I law x) = none := by
  rw [receiver_operation_square]
  simp [execute,outside]

end AASCKleinGordon.StructuralSM.RetainedSource
