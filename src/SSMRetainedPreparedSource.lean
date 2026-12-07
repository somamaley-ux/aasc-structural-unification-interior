import SSMRetainedMixedHistories
import SSMOriginalSourceConcretePreparedWitness
import OSRNetworkPopulation

/-! A populated raw source has an actual nonzero native preparation and an
actual old scalar preparation, rather than a supplied success certificate.
The convenient flat-operand example proves inhabitation only; the receiver
and metric operations continue to range over every admitted metric operand.
This native/old port population is not the complete physical RPI/A1--A6 proof. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def populatedRawSource (H : {H : MetricSourceProbe Ω // H ∈ wickOriginalMetricNeighborhood Ω})
    (sites : Fin (n+1) → SRSpace) (phases : Fin (n+1) → ℝ) (lo hi : ℝ)
    (schedule : List (ExchangeRequest n)) (Y : ChargedSM.YukawaParameters I) :
    RawDiagramSource a s Ω n I where
  native := initialHistory a SSMOriginalSourceConcretePreparedWitness.mode
  old := ⟨populatedNetworkData a s Ω n
    (presentLicensedScalar a s Ω (scalarBaseObject a)
      (kgNRFamilyPreparation a (scalarBaseObject a).shape))
    H sites phases lo hi schedule,fun _ => 0⟩
  coefficients := Y

theorem populated_raw_source_gate
    (H : {H : MetricSourceProbe Ω // H ∈ wickOriginalMetricNeighborhood Ω})
    (sites : Fin (n+1) → SRSpace) (phases : Fin (n+1) → ℝ) (lo hi : ℝ)
    (ordered : lo ≤ hi) (schedule : List (ExchangeRequest n)) (Y : ChargedSM.YukawaParameters I) :
    sourceGate a s Ω n I (populatedRawSource a s Ω n I H sites phases lo hi schedule Y) :=
  ⟨actual_initial_native_gate a _ SSMOriginalSourceConcretePreparedWitness.mode_nonzero,
    populated_network_actual_sound a s Ω n _ H sites phases lo hi ordered schedule⟩

def preparedRawSource (Y : ChargedSM.YukawaParameters I) : RawDiagramSource a s Ω n I :=
  populatedRawSource a s Ω n I (srCommonFlatOperand Ω) (fun _ => 0) (fun _ => 0) 0 1 [] Y

theorem prepared_raw_source_gate (Y : ChargedSM.YukawaParameters I) :
    sourceGate a s Ω n I (preparedRawSource a s Ω n I Y) :=
  populated_raw_source_gate a s Ω n I _ _ _ 0 1 (by norm_num) [] Y

def preparedMixedHistory (Y : ChargedSM.YukawaParameters I) : MixedHistory a s Ω n I :=
  ⟨preparedRawSource a s Ω n I Y,[]⟩

theorem prepared_mixed_history_gate (Y : ChargedSM.YukawaParameters I) :
    historyGate a s Ω n I (preparedMixedHistory a s Ω n I Y) :=
  ⟨prepared_raw_source_gate a s Ω n I Y,rfl⟩

end AASCKleinGordon.StructuralSM.RetainedSource
