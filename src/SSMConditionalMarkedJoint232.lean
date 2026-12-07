import SSMOriginalSharedFacePair230

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMConditionalMarkedJoint232

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.CanonicalLicensing.SRIntegration AASCMetricConstruction
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon.StructuralSM.NativeOrderDeformation
open SSMOriginalReceivingNeutralHistories
open AASC.SMOriginalJointLedger159 AASC.SMOriginalLiveOrder160
open AASC.SMA5 AASC.SMPreparedSource

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (F : OriginalFamilyBasis I) (mass : {r : ℝ // 0 < r})
variable (cut : Opens CoordinatePoint) (metric : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

/-- The two original continuations from the marked cut, with their original
operation order and the same independently admitted metric operand. -/
def markedWord : Bool → List (SourceOperation (⊤ : Opens CoordinatePoint) 1)
  | false => orderFirst a s ⊤ 1 I (liveRaw a s I z F mass cut) metric
      SSMOriginalSourceConcretePreparedWitness.mode 1
  | true => metricFirst a s ⊤ 1 I (liveRaw a s I z F mass cut) metric
      SSMOriginalSourceConcretePreparedWitness.mode 1

variable {Interior : Type} {D : Interior} {y : OriginalYD Interior D}
variable (formation : OriginalPreparation y) (owner : y.a1.Presentation y.target)

local notation "Pres" => y.a1.Presentation y.target
local notation "Hist" => NeutralHistory a s (⊤ : Opens CoordinatePoint) 1 I
local notation "BQuery" => y.boundaryFamily.Query y.target AASC.SMA5.LedgerRole.boundary

/-- Scoped source input only. The two witnesses are original same-site A1
arrows, with original full Omega and source/target read data. The fixed
readers identify their formation, boundary query, and entire native history
before evaluation. No equality of answers is a premise. -/
structure JointStage4Licence
    (historyAt : OriginalPreparation y → Pres → Hist)
    (queryAt : OriginalPreparation y → y.a1.Interface y.target y.target → BQuery)
    (query : BQuery) where
  target : Bool → Pres
  arrow : (branch : Bool) → A1SourceArrow y.a1 y.target y.target owner (target branch)
  startExact : historyAt formation owner = ⟨liveNeutral a s I z F mass cut, []⟩
  continuationExact : ∀ branch, historyAt formation (target branch) =
    ⟨liveNeutral a s I z F mass cut, markedWord a s I z F mass cut metric branch⟩
  boundaryExact : ∀ branch, queryAt formation (arrow branch).interface = query

variable {a s I z F mass cut metric formation owner}


/-- Compare the marked boundary answers by the original A4 standing relation
through the common owner. This is a quotient equality of the original answer
family, without identifying the two native continuation words. -/
theorem joint_marked_boundary_class
    {historyAt : OriginalPreparation y → y.a1.Presentation y.target →
      NeutralHistory a s (⊤ : Opens CoordinatePoint) 1 I}
    {queryAt : OriginalPreparation y → y.a1.Interface y.target y.target →
      y.boundaryFamily.Query y.target LedgerRole.boundary}
    {query : y.boundaryFamily.Query y.target LedgerRole.boundary}
    (licence : JointStage4Licence a s I z F mass cut metric formation owner historyAt queryAt query) :
    (y.boundaryFamily.answerEq y.target .boundary query).r
      (y.boundaryFamily.read y.target (y.localData y.target (licence.target false)) .boundary query)
      (y.boundaryFamily.read y.target (y.localData y.target (licence.target true)) .boundary query) := by
  have first := y.localA4Compatibility y.target owner (licence.target false) (licence.arrow false)
  have second := y.localA4Compatibility y.target owner (licence.target true) (licence.arrow true)
  let eqv := y.boundaryFamily.answerEq y.target .boundary query
  exact eqv.trans (eqv.symm (first .boundary query)) (second .boundary query)

/-- At the fixed owner's licensed targets the original Stage4 executor yields
the full reached replies, original metric licence and exact clean trace on
each branch. The witnesses never identify the two original operation words. -/
theorem joint_marked_continuations_readback
    {historyAt : OriginalPreparation y → y.a1.Presentation y.target →
      NeutralHistory a s (⊤ : Opens CoordinatePoint) 1 I}
    {queryAt : OriginalPreparation y → y.a1.Interface y.target y.target →
      y.boundaryFamily.Query y.target LedgerRole.boundary}
    {query : y.boundaryFamily.Query y.target LedgerRole.boundary}
    (licence : JointStage4Licence a s I z F mass cut metric formation owner historyAt queryAt query) (law : LocalLaw.LocalLawParameters) (branch : Bool) :
    let h := historyAt formation (licence.target branch)
    let endpoint := orderedNeutral a s I z F mass cut metric
    neutralRun a s ⊤ 1 I h.program h.original = some endpoint ∧
    enrichedFirstFailure a s ⊤ 1 I h = none ∧
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law)
      h (some (originalEHActMetric metric.val)) ∧
    ∀ q : SSMOriginalReceivingNeutralMetricTask.WholeQuestion ⊤ 1 I,
      SSMOriginalReceivingNeutralMetricTask.actualAnswers a s ⊤ 1 I law h q =
        some (neutralCompleteObserve a s ⊤ 1 I law endpoint q) := by
  dsimp only
  rw [licence.continuationExact branch]
  have runs := live_neutral_order_runs a s I z F mass cut metric
  have reached : neutralRun a s ⊤ 1 I (markedWord a s I z F mass cut metric branch)
      (liveNeutral a s I z F mass cut) = some (orderedNeutral a s I z F mass cut metric) := by
    cases branch
    · exact runs.1
    · exact runs.2
  refine ⟨reached, (neutral_no_failure_iff_actual_endpoint a s ⊤ 1 I _ _).mpr ⟨_, reached⟩, ?_⟩
  apply both_histories_metric_license a s I z F mass cut metric law
  cases branch
  · exact Or.inl rfl
  · exact Or.inr rfl

end AASC.SMConditionalMarkedJoint232





#check AASC.SMConditionalMarkedJoint232.markedWord
#print axioms AASC.SMConditionalMarkedJoint232.markedWord
#check AASC.SMConditionalMarkedJoint232.joint_marked_boundary_class
#print axioms AASC.SMConditionalMarkedJoint232.joint_marked_boundary_class
#check AASC.SMConditionalMarkedJoint232.joint_marked_continuations_readback
#print axioms AASC.SMConditionalMarkedJoint232.joint_marked_continuations_readback
