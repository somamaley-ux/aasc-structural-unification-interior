import SSMFermionJetPointwiseCurrent

/-! Descent is justified by the ACTUAL complete metric field, not by a
norm, a preferred frame, or an equality of current labels alone. The
constructed point frame is a choice from the same existence proposition;
equal metric fields yield equal choices by proof irrelevance. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open AASCSemanticExhaustion AASCMetricConstruction RetainedSource.FlatWeyl
universe u
variable {Ω : TopologicalSpace.Opens CoordinatePoint}

theorem fermion_eh_point_frame_metric_congr (H K : MetricSourceProbe Ω)
    (hH : H∈wickOriginalMetricNeighborhood Ω) (hK : K∈wickOriginalMetricNeighborhood Ω)
    (same : originalEHActMetric H=originalEHActMetric K) (p : CoordinatePoint) :
    admittedEHPointFrame H hH p=admittedEHPointFrame K hK p := by
  unfold admittedEHPointFrame
  congr 1
  rw [same]

variable (I : Type u) [Fintype I]

theorem fermion_eh_current_metric_congr (H K : MetricSourceProbe Ω)
    (hH : H∈wickOriginalMetricNeighborhood Ω) (hK : K∈wickOriginalMetricNeighborhood Ω)
    (same : originalEHActMetric H=originalEHActMetric K) (p : CoordinatePoint)
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ) :
    fermionEHCurrent I H hH p T=fermionEHCurrent I K hK p T := by
  unfold fermionEHCurrent
  rw [fermion_eh_point_frame_metric_congr H K hH hK same p]

end AASCKleinGordon.StructuralSM.GradedGauge
