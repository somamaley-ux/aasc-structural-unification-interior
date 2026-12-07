import SSMRetainedHiggsGaugeCurrent
import SSMRetainedPreparedSource

/-! The bosonic current is a computed reader of the already registered
actual metric coordinate. Its quotient descent and EH square therefore use
that same operand. The nonzero example uses the actual admitted zero EH
operand and does not identify arbitrary EH perturbations with the flat one. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASC.KernelReference
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def receiverCurrentMetric (law : LocalLaw.LocalLawParameters) :
    SourceReceiver a s Ω n I law → MetricField :=
  ContextualQuotient.readCoordinate (completeObserve a s Ω n I law) (.original .metric)

def sourceHiggsCurrent (x : RawDiagramSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) : ℝ :=
  higgsGaugeCurrent (currentMetric a s Ω n I x p) A B H dH

def receiverHiggsCurrent (law : LocalLaw.LocalLawParameters)
    (r : SourceReceiver a s Ω n I law) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) : ℝ :=
  higgsGaugeCurrent (receiverCurrentMetric a s Ω n I law r p) A B H dH

theorem actual_current_receiver_square (law : LocalLaw.LocalLawParameters)
    (x : RawDiagramSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    receiverHiggsCurrent a s Ω n I law (present a s Ω n I law x) p A B H dH =
      sourceHiggsCurrent a s Ω n I x p A B H dH := rfl

theorem actual_current_uses_same_eh_operand (law : LocalLaw.LocalLawParameters)
    (κ Λ : ℝ) (coupling : κ ≠ 0) (i : Fin (n+1))
    (x : RawDiagramSource a s Ω n I) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    higgsGaugeCurrent
      (restrictedEHMetric a s Ω (licensedEHResponse a s Ω
        (receiverEH a s Ω n I law κ Λ coupling i (present a s Ω n I law x))) p) A B H dH =
      sourceHiggsCurrent a s Ω n I x p A B H dH := by
  rw [actual_eh_metric_operand_square]
  rfl

theorem actual_received_current_is_density_derivative (law : LocalLaw.LocalLawParameters)
    (r : SourceReceiver a s Ω n I law) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    HasDerivAt (fun t => higgsGaugeMetricDensity (receiverCurrentMetric a s Ω n I law r p)
      law.higgsLambda law.higgsV (fun j => A j + t * B j) H dH)
      (receiverHiggsCurrent a s Ω n I law r p A B H dH) 0 :=
  actual_gauge_current_is_density_variation _ _ _ _ _ _ _

theorem actual_metric_operation_recomputes_current (law : LocalLaw.LocalLawParameters)
    (K : MetricSourceProbe Ω) (x y : RawDiagramSource a s Ω n I)
    (success : execute a s Ω n I (.varyMetric K) x = some y) (p : CoordinatePoint)
    (A B : AbelianConnectionJet) (H : LocalLaw.Higgs.Doublet) (dH : HiggsJet) :
    receiverHiggsCurrent a s Ω n I law (present a s Ω n I law y) p A B H dH =
      higgsGaugeCurrent (originalEHActMetric (x.old.data.metric.val + K) p) A B H dH := by
  rw [actual_current_receiver_square]
  unfold sourceHiggsCurrent
  rw [metric_operation_recomputes_actual_metric a s Ω n I K x y success]

theorem prepared_actual_current_nonzero_value (Y : ChargedSM.YukawaParameters I)
    (p : CoordinatePoint) :
    sourceHiggsCurrent a s Ω n I (preparedRawSource a s Ω n I Y) p
      0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet = -6 := by
  unfold sourceHiggsCurrent
  rw [actual_current_probe_value]
  have operand : currentMetric a s Ω n I (preparedRawSource a s Ω n I Y) p = metric := by
    change originalEHActMetric (0 : MetricSourceProbe Ω) p = metric
    rw [sr_zero_operand_is_same_flat_metric,original_eh_native_flat_value]
  rw [operand,canonical_metric_inverse]
  rw [nativeRealClockVolume,canonical_lorentz_metric_det]
  norm_num [metric,Matrix.diagonal]

theorem prepared_actual_current_nonzero (Y : ChargedSM.YukawaParameters I)
    (p : CoordinatePoint) :
    sourceHiggsCurrent a s Ω n I (preparedRawSource a s Ω n I Y) p
      0 higgsCurrentProbeDirection higgsCurrentProbeField higgsCurrentProbeJet ≠ 0 := by
  rw [prepared_actual_current_nonzero_value]
  norm_num

end AASCKleinGordon.StructuralSM.RetainedSource
