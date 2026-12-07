import SSMConditionalMarkedJoint232

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMMarkedStage4Reference233

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.OperationalSR AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference
open AASC.SMOriginalLiveOrder160 AASC.SMConditionalMarkedJoint232
open AASC.SMA5 AASC.SMPreparedSource SSMOriginalReceivingNeutralHistories

attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable {a : Parameters} {s : ℝ} {I : Type} [Fintype I] [DecidableEq I]
variable {z : EdgePhases I} {F : OriginalFamilyBasis I} {mass : {r : ℝ // 0 < r}}
variable {cut : Opens CoordinatePoint} {metric : AdmittedMetricTarget (⊤ : Opens CoordinatePoint)}
variable {Interior : Type} {D : Interior} {y : OriginalYD Interior D}
variable {formation : OriginalPreparation y} {owner : y.a1.Presentation y.target}

/-- The native registered reference at the marked network site is computed
from the endpoint of each attached word. Its original scalar and EH reply
types and optional result are retained. -/
theorem marked_stage4_native_reference
    {historyAt : OriginalPreparation y → y.a1.Presentation y.target →
      NeutralHistory a s (⊤ : Opens CoordinatePoint) 1 I}
    {queryAt : OriginalPreparation y → y.a1.Interface y.target y.target →
      y.boundaryFamily.Query y.target LedgerRole.boundary}
    {query : y.boundaryFamily.Query y.target LedgerRole.boundary}
    (licence : JointStage4Licence a s I z F mass cut metric formation owner historyAt queryAt query)
    (law : LocalLaw.LocalLawParameters) (κ Λ : ℝ) (coupling : κ ≠ 0)
    (branch : Bool)
    (q : RegisteredQuestion (KGFamilyQuestion a (⊤ : Opens CoordinatePoint) (kgOriginalObject a))) :
    let h := historyAt formation (licence.target branch)
    let endpoint := orderedNeutral a s I z F mass cut metric
    let gate := ordered_neutral_gate a s I z F mass cut metric
    let network := presentLicensedNetwork a s (⊤ : Opens CoordinatePoint) 1 endpoint.old gate.2
    let joint := licensedNetworkToOld a s (⊤ : Opens CoordinatePoint) 1 network 0
    let eh := licensedSRMetric a s (⊤ : Opens CoordinatePoint) κ Λ coupling joint
    (neutralRun a s ⊤ 1 I h.program h.original).map
        (fun reached => networkRawJoint a s ⊤ 1 reached.old 0) =
      some (licensedJointSRSource a s ⊤ joint) ∧
    licensedSRScalar a s ⊤ joint = endpoint.old.data.scalar ∧
    restrictedEHMetric a s ⊤ (licensedEHResponse a s ⊤ eh) =
      currentMetric a s ⊤ 1 I (neutralToRaw a s ⊤ 1 I endpoint) ∧
    (licensedReadout a s ⊤ eh []).answer (.inr (mapRegisteredQuestion kgFamilyQuestionInChart q)) =
      (licensedScalarReference a s ⊤ (scalarBaseObject a) endpoint.old.data.scalar
        (mapRegisteredQuestion kgNROldQuestion q)).map Sum.inr ∧
    enrichedFirstFailure a s ⊤ 1 I h = none := by
  intro h endpoint gate network joint eh
  have attached := joint_marked_continuations_readback licence law branch
  have stage4 := kernel_faithful_operational_sr a s κ Λ coupling
  refine ⟨?_, (stage4.receipt_licensed_network_old_preparations_square ⊤ 1 network 0).1,
    stage4.receipt_licensed_network_same_metric_operand ⊤ 1 network 0 κ Λ coupling,
    stage4.receipt_licensed_network_complete_registered_reference ⊤ 1 network 0 κ Λ coupling q,
    attached.2.1⟩
  have original := stage4.receipt_licensed_network_old_actual_raw_source_square
    ⊤ 1 endpoint.old gate.2 0
  have reached : neutralRun a s ⊤ 1 I h.program h.original = some endpoint := attached.1
  rw [reached, Option.map_some, original]

end AASC.SMMarkedStage4Reference233


#check AASC.SMMarkedStage4Reference233.marked_stage4_native_reference
#print axioms AASC.SMMarkedStage4Reference233.marked_stage4_native_reference
