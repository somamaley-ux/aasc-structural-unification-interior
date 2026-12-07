import SSMOriginalJointLedger159Validation
import SSMSourceOrderOriginalHistoryReception
import WickAdmittedMetricPaths

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalLiveOrder160

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace Filter
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon.StructuralSM.NativeOrderDeformation
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission SSMOriginalSourceRawProfile
open SSMOriginalReceivingRetainedPhaseInterpreter
open SSMOriginalReceivingR3HistoryBoundary SSMOriginalReceivingR4HistoryComparison
open AASC.SMOriginalJointLedger159
open scoped Topology SchwartzMap

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint)

/-- Raw operand of the actual neutral preparation after cutting its registered network. -/
abbrev liveRaw : RawDiagramSource a s ⊤ 1 I :=
  neutralToRaw a s ⊤ 1 I (liveNeutral a s I z F μ J)

local notation "cutRaw" => liveRaw a s I z F μ J
local notation "cutMode" => SSMOriginalSourceConcretePreparedWitness.mode

/-- The original empty preparation word and occupied native mode are retained on this
    network. The whole-source gate and the two distinct kernel guards are computed there. -/
theorem live_order_kernel_guards :
    (cutRaw).native = initialHistory a cutMode ∧
    sourceGate a s ⊤ 1 I cutRaw ∧
    endpoint a (cutRaw).native ∉ kernelStage a cutMode 1 ∧
    endpoint a (cutRaw).native ∈ kernelStage a cutMode 2 :=
  ⟨rfl, live_gate_from_preparation a s I z F μ J,
    actual_occupied_source_is_not_first_kernel_member a cutMode
      SSMOriginalSourceConcretePreparedWitness.mode_nonzero,
    actual_occupied_source_is_second_kernel_member a cutMode
      SSMOriginalSourceConcretePreparedWitness.mode_nonzero⟩

variable (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

/-- Both actual two-call words reach the displayed current raw source. Its old
    operand changes only at the admitted metric and its native history records the order call. -/
theorem live_order_metric_raw_runs :
    let x := cutRaw
    let y := retarget a s ⊤ 1 I (afterOrder a s ⊤ 1 I x cutMode 1) H
    runWord a s ⊤ 1 I (orderFirst a s ⊤ 1 I x H cutMode 1) x = some y ∧
    runWord a s ⊤ 1 I (metricFirst a s ⊤ 1 I x H cutMode 1) x = some y := by
  have guards := live_order_kernel_guards a s I z F μ J
  exact actual_partial_order_metric_square a s ⊤ 1 I cutRaw H cutMode 1
    guards.2.1.1 guards.2.2.1

/-- Both ordered histories qualify from the same original input. Their interpreted
    programs remain distinct even though their current raw endpoints agree. -/
theorem live_order_histories_qualified :
    let x := cutRaw
    let left := orderFirst a s ⊤ 1 I x H cutMode 1
    let right := metricFirst a s ⊤ 1 I x H cutMode 1
    historyGate a s ⊤ 1 I ⟨x,left⟩ ∧ historyGate a s ⊤ 1 I ⟨x,right⟩ ∧
      word a ⊤ 1 left ≠ word a ⊤ 1 right := by
  have guards := live_order_kernel_guards a s I z F μ J
  have q := actual_both_same_original_mixed_histories_are_qualified a s ⊤ 1 I
    cutRaw H cutMode 1 guards.2.1 guards.2.2.1
  exact ⟨q.1, q.2, actual_interpreted_ordered_programs_are_distinct a s ⊤ 1 I cutRaw H cutMode 1⟩

/-- At any supplied Hilbert base, the measured program of each admitted history
    has its original R3 role path from the embedding of this very input. -/
theorem live_order_original_role_paths (u : FockHilbert a) :
    let x := cutRaw
    let b := embed a s ⊤ 1 I u x
    SSMOriginalReceivingR3HistoryBoundary.Path a s ⊤ 1 (Cargo I) b
      (ofProgram a s ⊤ 1 (Cargo I) b [])
      (ofProgram a s ⊤ 1 (Cargo I) b (word a ⊤ 1 (orderFirst a s ⊤ 1 I x H cutMode 1))) ∧
    SSMOriginalReceivingR3HistoryBoundary.Path a s ⊤ 1 (Cargo I) b
      (ofProgram a s ⊤ 1 (Cargo I) b [])
      (ofProgram a s ⊤ 1 (Cargo I) b (word a ⊤ 1 (metricFirst a s ⊤ 1 I x H cutMode 1))) := by
  have guards := live_order_kernel_guards a s I z F μ J
  exact actual_order_deformation_constructs_original_role_paths a s ⊤ 1 I u cutRaw H
    cutMode 1 guards.2.1 guards.2.2.1

/-- Increasing the requested native order to two retains the failed occurrence at
    position zero or one according to the branch, in both the source and the R3 interpreter. -/
theorem live_order_outer_failures (u : FockHilbert a) :
    let x := cutRaw
    let left := orderFirst a s ⊤ 1 I x H cutMode 2
    let right := metricFirst a s ⊤ 1 I x H cutMode 2
    let b := embed a s ⊤ 1 I u x
    sourceFirstFailure a s ⊤ 1 I left x = some 0 ∧ sourceFirstFailure a s ⊤ 1 I right x = some 1 ∧
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s ⊤ 1 (Cargo I) (word a ⊤ 1 left) b = some 0 ∧
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s ⊤ 1 (Cargo I) (word a ⊤ 1 right) b = some 1 := by
  have guards := live_order_kernel_guards a s I z F μ J
  have raw := actual_failed_order_keeps_different_outer_occurrence_indices a s ⊤ 1 I cutRaw H
    cutMode 2 guards.2.1.1 guards.2.2.2
  have received := actual_outer_original_failed_order_occurrences_are_not_reset a s ⊤ 1 I u cutRaw H
    cutMode 2 guards.2.1.1 guards.2.2.2
  exact ⟨raw.1,raw.2,received⟩

/-- The original EH straight path supplies every sufficiently small target itself.
    Both orders return its retargeted endpoint from the original registered network. -/
theorem live_local_order_family (direction : MetricSourceProbe (⊤ : Opens CoordinatePoint)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ target : AdmittedMetricTarget (⊤ : Opens CoordinatePoint),
      target.val = t • direction ∧
      let x := cutRaw
      let y := retarget a s ⊤ 1 I (afterOrder a s ⊤ 1 I x cutMode 1) target
      runWord a s ⊤ 1 I (orderFirst a s ⊤ 1 I x target cutMode 1) x = some y ∧
      runWord a s ⊤ 1 I (metricFirst a s ⊤ 1 I x target cutMode 1) x = some y := by
  have localAdmitted := (wickAdmittedStraightPath (⊤ : Opens CoordinatePoint) direction).local_admitted
  filter_upwards [localAdmitted] with t inside
  exact ⟨⟨t • direction, inside⟩, rfl, live_order_metric_raw_runs a s I z F μ J _⟩

end AASC.SMOriginalLiveOrder160

namespace AASC.SMOriginalLiveOrder160

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]

/-- Replaying a raw history with the source's own neutral cargo recovers the whole
    neutral result, including failure. Every successful step retains that cargo. -/
theorem neutral_original_word_replay (word : List (SourceOperation ⊤ 1))
    (u : NeutralSource a s ⊤ 1 I) :
    neutralRun a s ⊤ 1 I word u =
      (runWord a s ⊤ 1 I word (neutralToRaw a s ⊤ 1 I u)).map
        (fun y => {u with native := y.native, old := y.old}) := by
  induction word generalizing u with
  | nil => rfl
  | cons op rest ih =>
    cases raw : execute a s ⊤ 1 I op (neutralToRaw a s ⊤ 1 I u) with
    | none =>
      have step : neutralExecute a s ⊤ 1 I op u = none := by
        simp only [neutralExecute,raw,Option.map_none]
      change (neutralExecute a s ⊤ 1 I op u).bind _ =
        ((execute a s ⊤ 1 I op (neutralToRaw a s ⊤ 1 I u)).bind _).map _
      rw [step,raw]
      rfl
    | some y =>
      let v := {u with native := y.native, old := y.old}
      have step : neutralExecute a s ⊤ 1 I op u = some v := by
        simp only [neutralExecute,raw,Option.map_some,v]
      have square := neutral_operation_exact_raw_square a s ⊤ 1 I op u
      rw [step,raw] at square
      have back : neutralToRaw a s ⊤ 1 I v = y := Option.some.inj square
      calc
        neutralRun a s ⊤ 1 I (op :: rest) u = neutralRun a s ⊤ 1 I rest v := by
          change (neutralExecute a s ⊤ 1 I op u).bind _ = _
          rw [step]
          rfl
        _ = (runWord a s ⊤ 1 I rest y).map (fun out => {u with native := out.native, old := out.old}) :=
          (ih v).trans (congrArg (fun input => (runWord a s ⊤ 1 I rest input).map
            (fun out => {u with native := out.native, old := out.old})) back)
        _ = _ := by
          change _ = ((execute a s ⊤ 1 I op (neutralToRaw a s ⊤ 1 I u)).bind _).map _
          rw [raw]
          rfl

theorem neutral_history_append_run (first more : List (SourceOperation ⊤ 1))
    (u : NeutralSource a s ⊤ 1 I) :
    neutralRun a s ⊤ 1 I (first ++ more) u =
      (neutralRun a s ⊤ 1 I first u).bind (neutralRun a s ⊤ 1 I more) := by
  induction first generalizing u with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append,neutralRun]
    cases step : neutralExecute a s ⊤ 1 I op u with
    | none => rfl
    | some v => exact ih v

/-- A computed endpoint on a gated input licenses precisely its own EH metric.
    Every typed answer comes from the same complete endpoint. -/
theorem admitted_endpoint_history_license (law : LocalLaw.LocalLawParameters)
    (u v : NeutralSource a s ⊤ 1 I) (w : List (SourceOperation ⊤ 1))
    (gate : neutralSourceGate a s ⊤ 1 I u) (run : neutralRun a s ⊤ 1 I w u = some v) :
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law)
      (⟨u,w⟩ : NeutralHistory a s ⊤ 1 I) (some (currentMetric a s ⊤ 1 I (neutralToRaw a s ⊤ 1 I v))) ∧
    ∀ q : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨u,w⟩ q =
      some (neutralCompleteObserve a s ⊤ 1 I law v q) := by
  constructor
  · apply (canonical_license_exact_original_metric_projection a s ⊤ 1 I law _ _).mpr
    refine ⟨⟨gate,(neutral_no_failure_iff_actual_endpoint a s ⊤ 1 I w u).mpr ⟨v,run⟩⟩,?_⟩
    change some _ = (neutralRun a s ⊤ 1 I w u).map _
    rw [run,Option.map_some]
  · intro q
    change (neutralRun a s ⊤ 1 I w u).map _ = _
    rw [run,Option.map_some]

variable (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))
local notation "L" => liveNeutral a s I z F μ J
local notation "R" => liveRaw a s I z F μ J
local notation "M" => SSMOriginalSourceConcretePreparedWitness.mode

/-- Explicit endpoint of the two admitted histories. Only the native history and
    the metric field of the source network have changed. -/
def orderedNeutral : NeutralSource a s ⊤ 1 I :=
  let y := retarget a s ⊤ 1 I (afterOrder a s ⊤ 1 I R M 1) H
  {L with native := y.native, old := y.old}

local notation "E" => orderedNeutral a s I z F μ J H
local notation "orderWord" => orderFirst a s ⊤ 1 I R H M
local notation "metricWord" => metricFirst a s ⊤ 1 I R H M

theorem live_neutral_order_runs :
    neutralRun a s ⊤ 1 I (orderWord 1) L = some E ∧
    neutralRun a s ⊤ 1 I (metricWord 1) L = some E := by
  have raw := live_order_metric_raw_runs a s I z F μ J H
  constructor
  · exact (neutral_original_word_replay a s I _ L).trans
      (congrArg (Option.map (fun out : RawDiagramSource a s ⊤ 1 I => {L with native := out.native, old := out.old})) raw.1)
  · exact (neutral_original_word_replay a s I _ L).trans
      (congrArg (Option.map (fun out : RawDiagramSource a s ⊤ 1 I => {L with native := out.native, old := out.old})) raw.2)

theorem ordered_neutral_gate : neutralSourceGate a s ⊤ 1 I E := by
  have guards := live_order_kernel_guards a s I z F μ J
  exact actual_both_branches_preserve_calculated_source_gate a s ⊤ 1 I R H M 1
    guards.2.1 guards.2.2.1

/-- Each ordered history started at the same cut. Its licence reads the installed
    metric and its answers read the entire new endpoint, even for metric-sensitive queries. -/
theorem both_histories_metric_license (law : LocalLaw.LocalLawParameters)
    (w : List (SourceOperation ⊤ 1)) (ordered : w = orderWord 1 ∨ w = metricWord 1) :
    constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law)
      (⟨L,w⟩ : NeutralHistory a s ⊤ 1 I) (some (originalEHActMetric H.val)) ∧
    ∀ q : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨L,w⟩ q =
      some (neutralCompleteObserve a s ⊤ 1 I law E q) := by
  have runs := live_neutral_order_runs a s I z F μ J H
  have run : neutralRun a s ⊤ 1 I w L = some E := by
    rcases ordered with rfl | rfl
    · exact runs.1
    · exact runs.2
  exact admitted_endpoint_history_license a s I law L E w
    (live_gate_from_preparation a s I z F μ J) run

/-- The order-two failure is observed in the complete neutral history. Appending
    operations keeps the original failure index and excludes every metric licence. -/
theorem both_failed_histories_keep_rejection (law : LocalLaw.LocalLawParameters) :
    let h₀ : NeutralHistory a s ⊤ 1 I := ⟨L,orderWord 2⟩
    let h₁ : NeutralHistory a s ⊤ 1 I := ⟨L,metricWord 2⟩
    ∀ (tail : List (SourceOperation ⊤ 1)) (m : Option MetricField),
      let left := SSMOriginalReceivingNeutralHistories.append a s ⊤ 1 I h₀ tail
      let right := SSMOriginalReceivingNeutralHistories.append a s ⊤ 1 I h₁ tail
      enrichedFirstFailure a s ⊤ 1 I left = some 0 ∧ enrichedFirstFailure a s ⊤ 1 I right = some 1 ∧
      ¬constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) left m ∧
      ¬constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law) right m := by
  intro h₀ h₁ tail m left right
  have guards := live_order_kernel_guards a s I z F μ J
  have failures := actual_failed_order_keeps_different_outer_occurrence_indices a s ⊤ 1 I R H M 2
    guards.2.1.1 guards.2.2.2
  have f₀ : enrichedFirstFailure a s ⊤ 1 I h₀ = some 0 :=
    (actual_neutral_first_failure_raw_square a s ⊤ 1 I (orderWord 2) L).trans failures.1
  have f₁ : enrichedFirstFailure a s ⊤ 1 I h₁ = some 1 :=
    (actual_neutral_first_failure_raw_square a s ⊤ 1 I (metricWord 2) L).trans failures.2
  exact ⟨(actual_enriched_failure_never_repaired a s ⊤ 1 I h₀ 0 f₀ tail).1,
    (actual_enriched_failure_never_repaired a s ⊤ 1 I h₁ 1 f₁ tail).1,
    failed_mixed_occurrence_has_no_metric_license a s ⊤ 1 I law h₀ 0 f₀ tail m,
    failed_mixed_occurrence_has_no_metric_license a s ⊤ 1 I law h₁ 1 f₁ tail m⟩

end AASC.SMOriginalLiveOrder160

namespace AASC.SMOriginalLiveOrder160

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.SourceOrderOriginal AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158 AASC.SMOriginalJointLedger159

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))
  (law : LocalLaw.LocalLawParameters)

local notation "beforeOrder" => liveNeutral a s I z F μ J
local notation "afterBoth" => orderedNeutral a s I z F μ J H
local notation "metricTask" => SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law

/-- The whole old network differs only at the metric. Both site receivers
    still read the original scalar preparation, with the new admitted metric. -/
theorem ordered_network_ports :
    let x := beforeOrder
    let y := afterBoth
    y.old = {x.old with data := {x.old.data with metric := H}} ∧
    y.old.data.schedule = [protocolRequest] ∧ y.old.data.region = x.old.data.region ∧
    y.phases = z ∧ y.basis = F ∧ y.massScale = μ ∧
    currentMetric a s ⊤ 1 I (neutralToRaw a s ⊤ 1 I y) = originalEHActMetric H.val ∧
    ∀ i : Fin 2,
      let site := licensedNetworkSite a s ⊤ 1 y.old (ordered_neutral_gate a s I z F μ J H).2 i
      licensedSRScalar a s ⊤ site = presentLicensedScalar a s ⊤ (scalarBaseObject a)
        (kgNRFamilyPreparation a (scalarBaseObject a).shape) ∧
      (licensedJointSRSource a s ⊤ site).metric = H ∧
      (licensedJointSRSource a s ⊤ site).clock = (networkRawJoint a s ⊤ 1 x.old i).clock :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl, fun _ => ⟨rfl,rfl,rfl⟩⟩

/-- The original radar, ruler and measuring domains read the same physical
    operands on the two sides, with their complete schedule, paths and clock guards. -/
theorem ordered_instrument_domains :
    let d := (beforeOrder).old.data
    let e := (afterBoth).old.data
    (∀ k c, requestDomain a s ⊤ 1 e k c ↔ requestDomain a s ⊤ 1 d k c) ∧
    (∀ i j t, rulerDomain a s ⊤ 1 e i j t ↔ rulerDomain a s ⊤ 1 d i j t) ∧
    (∀ Q i j, measuringDomain a s ⊤ 1 e Q i j ↔ measuringDomain a s ⊤ 1 d Q i j) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- Each guarded answer, including its own event payload or failure, is invariant
    across the occupied order call and metric update. -/
theorem ordered_instrument_readback :
    let d := (beforeOrder).old.data
    let e := (afterBoth).old.data
    (∀ k c, radarRead a s ⊤ 1 e k c = radarRead a s ⊤ 1 d k c) ∧
    (∀ i j t, rulerRead a s ⊤ 1 e i j t = rulerRead a s ⊤ 1 d i j t) ∧
    (∀ Q i j, measuringRead a s ⊤ 1 e Q i j = measuringRead a s ⊤ 1 d Q i j) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- On one proper cut and at every independently admitted metric, each of
    the three original warrants holds at the reached endpoint. Each instrument
    separately extends either ordered history from this same cut. -/
theorem ordered_joint_certificates :
    let marked := instrumentSource a s I z F μ
    ∃ (J' : Opens CoordinatePoint) (q : CoordinatePoint), marked.point ∈ J' ∧
      q 0 = marked.point 0 ∧ srEventCoordinates.symm q ∈ marked.base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J' marked).base.old.data.region ∧
      ∀ T : AdmittedMetricTarget (⊤ : Opens CoordinatePoint),
        let u := liveNeutral a s I z F μ J'
        let v := orderedNeutral a s I z F μ J' T
        let r := liveRaw a s I z F μ J'
        let m := SSMOriginalSourceConcretePreparedWitness.mode
        let query : MeasuringQuery := ⟨v.old.data.frame,v.old.data.origin,2⟩
        ∀ op : NetworkOperation 1,
          op = .certifyRadar 0 2 ∨ op = .certifyRuler 0 1 2 ∨ op = .certifyMeasuring query 0 1 →
          (networkTask a s ⊤ 1).contOriginalWarrant v.old op v.old ∧
          constructedLicensing metricTask (⟨v,[.old op]⟩ : NeutralHistory a s ⊤ 1 I)
            (some (originalEHActMetric T.val)) ∧
          (∀ question : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨v,[.old op]⟩ question =
            some (neutralCompleteObserve a s ⊤ 1 I law v question)) ∧
          ∀ w : List (SourceOperation ⊤ 1),
            w = orderFirst a s ⊤ 1 I r T m 1 ∨ w = metricFirst a s ⊤ 1 I r T m 1 →
            neutralRun a s ⊤ 1 I (w ++ [.old op]) u = some v ∧
            constructedLicensing metricTask (⟨u,w ++ [.old op]⟩ : NeutralHistory a s ⊤ 1 I)
              (some (originalEHActMetric T.val)) ∧
            ∀ question : WholeQuestion ⊤ 1 I, actualAnswers a s ⊤ 1 I law ⟨u,w ++ [.old op]⟩ question =
              some (neutralCompleteObserve a s ⊤ 1 I law v question) := by
  classical
  intro marked
  obtain ⟨J',q,inside,time,original,cut,_,_,originalRadar,originalRuler⟩ :=
    instruments_on_one_spatial_cut a s I z F μ
  refine ⟨J',q,inside,time,original,cut,?_⟩
  intro T u v r m query op allowed
  have gate : neutralSourceGate a s ⊤ 1 I v := ordered_neutral_gate a s I z F μ J' T
  have radar : requestDomain a s ⊤ 1 v.old.data 0 2 := originalRadar
  have ruler : rulerDomain a s ⊤ 1 v.old.data 0 1 2 := originalRuler
  have measure : measuringDomain a s ⊤ 1 v.old.data query 0 1 := ruler
  have step : networkOperation a s ⊤ 1 op v.old = some v.old := by
    rcases allowed with rfl | rfl | rfl
    · have selected : (if requestDomain a s ⊤ 1 v.old.data 0 2 then some v.old.data else none) =
          some v.old.data := if_pos radar
      exact congrArg (Option.map (fun d => {v.old with data := d})) selected
    · have selected : (if rulerDomain a s ⊤ 1 v.old.data 0 1 2 then some v.old.data else none) =
          some v.old.data := if_pos ruler
      exact congrArg (Option.map (fun d => {v.old with data := d})) selected
    · have selected : (if measuringDomain a s ⊤ 1 v.old.data query 0 1 then some v.old.data else none) =
          some v.old.data := if_pos measure
      exact congrArg (Option.map (fun d => {v.old with data := d})) selected
  have run : neutralRun a s ⊤ 1 I [.old op] v = some v := by
    change (((networkOperation a s ⊤ 1 op v.old).map
      (fun y => {neutralToRaw a s ⊤ 1 I v with old := y})).map
      (fun y => {v with native := y.native, old := y.old})).bind (fun y => some y) = some v
    simp only [step, Option.map_some, Option.bind_some, neutralToRaw]
  have endLicense := admitted_endpoint_history_license a s I law v v [.old op] gate run
  refine ⟨⟨step,gate.2⟩,endLicense.1,endLicense.2,?_⟩
  intro w branch
  have pair := live_neutral_order_runs a s I z F μ J' T
  have orderedRun : neutralRun a s ⊤ 1 I w u = some v := by
    rcases branch with rfl | rfl
    · exact pair.1
    · exact pair.2
  have fullRun : neutralRun a s ⊤ 1 I (w ++ [.old op]) u = some v := by
    simpa only [neutral_history_append_run a s I w [.old op] u, orderedRun, Option.bind_some] using run
  exact ⟨fullRun, admitted_endpoint_history_license a s I law u v (w ++ [.old op])
    (live_gate_from_preparation a s I z F μ J') fullRun⟩

end AASC.SMOriginalLiveOrder160

namespace AASC.SMOriginalLiveOrder160

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace Filter
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction
open SSMOriginalReceivingNeutralHistories SSMOriginalReceivingNeutralMetricTask
open AASC.SMOriginalJointLedger159
open scoped Topology

/-- Insert the original compact unit bump into the first symmetric metric coordinate. -/
noncomputable def liveMetricDirection : MetricSourceProbe (⊤ : Opens CoordinatePoint) :=
  let bump := wickLocalizationBump CoordinatePoint
  let test : ScalarSourceProbe (⊤ : Opens CoordinatePoint) :=
    ⟨bump, bump.contDiff, bump.hasCompactSupport, Set.subset_univ _⟩
  sourceTestInsertion 0 test

theorem live_metric_direction_at_origin : liveMetricDirection (0 : CoordinatePoint) 0 = 1 := by
  have unit := (wickLocalizationBump CoordinatePoint).one_of_mem_closedBall
    (Metric.mem_closedBall_self (wickLocalizationBump CoordinatePoint).rIn_pos.le)
  simpa [liveMetricDirection, sourceTestInsertion, sourceCoordinateInsertion,
    TestFunction.postcompCLM_apply, Function.comp_def] using unit

/-- The encoded 00 component reads the first symmetric source coordinate. -/
theorem live_metric_curve_time_component (t : ℝ) :
    originalEHActMetric (t • liveMetricDirection) 0 0 0 = wickNativeFlatMetric 0 0 0 + t := by
  change wickNativeFlatMetric 0 0 0 + t * liveMetricDirection (0 : CoordinatePoint) 0 = _
  rw [live_metric_direction_at_origin, mul_one]

/-- A positive parameter on the original straight metric path produces an actual
    nonzero admitted operand. Admission is checked on the original metric domain. -/
theorem positive_live_metric_target :
    ∃ (t : ℝ) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint)),
      0 < t ∧ H.val = t • liveMetricDirection ∧ H.val ≠ 0 := by
  have nearZero := (wickAdmittedStraightPath (⊤ : Opens CoordinatePoint) liveMetricDirection).local_admitted
  change {t : ℝ | t • liveMetricDirection ∈ wickOriginalMetricNeighborhood ⊤} ∈ 𝓝 (0 : ℝ) at nearZero
  obtain ⟨ε, positive, ball⟩ := Metric.mem_nhds_iff.mp nearZero
  have halfPositive : 0 < ε / 2 := half_pos positive
  have inside : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos halfPositive]
    exact half_lt_self positive
  refine ⟨ε / 2, ⟨(ε / 2) • liveMetricDirection, ball inside⟩, halfPositive, rfl, ?_⟩
  intro zero
  have entry := congrArg (fun h : MetricSourceProbe (⊤ : Opens CoordinatePoint) => h 0 0) zero
  change (ε / 2) * liveMetricDirection (0 : CoordinatePoint) 0 = 0 at entry
  rw [live_metric_direction_at_origin, mul_one] at entry
  exact halfPositive.ne' entry

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]
  (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint)

/-- The same nonzero admitted operand is installed by both original orders.
    Their canonical licences read its actual EH interpretation. -/
theorem nonzero_deformation_both_ordered_histories (law : LocalLaw.LocalLawParameters) :
    ∃ (t : ℝ) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint)),
      0 < t ∧ H.val = t • liveMetricDirection ∧ H.val ≠ 0 ∧
      let x := liveRaw a s I z F μ J
      let left := orderFirst a s ⊤ 1 I x H SSMOriginalSourceConcretePreparedWitness.mode 1
      let right := metricFirst a s ⊤ 1 I x H SSMOriginalSourceConcretePreparedWitness.mode 1
      let u := liveNeutral a s I z F μ J
      let v := orderedNeutral a s I z F μ J H
      originalEHActMetric u.old.data.metric.val 0 0 0 < originalEHActMetric H.val 0 0 0 ∧
      neutralRun a s ⊤ 1 I left u = some v ∧ neutralRun a s ⊤ 1 I right u = some v ∧
      ∀ w : List (SourceOperation ⊤ 1), w = left ∨ w = right →
        constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law)
          (⟨u,w⟩ : NeutralHistory a s ⊤ 1 I) (some (originalEHActMetric H.val)) := by
  obtain ⟨t,H,positive,scaled,nonzero⟩ := positive_live_metric_target
  refine ⟨t,H,positive,scaled,nonzero,?_⟩
  intro x left right u v
  have before : originalEHActMetric u.old.data.metric.val 0 0 0 = wickNativeFlatMetric 0 0 0 := by
    change wickNativeFlatMetric 0 0 0 + 0 = _
    exact add_zero _
  have changed : originalEHActMetric u.old.data.metric.val 0 0 0 < originalEHActMetric H.val 0 0 0 := by
    rw [before, scaled, live_metric_curve_time_component]
    exact lt_add_of_pos_right _ positive
  have runs := live_neutral_order_runs a s I z F μ J H
  exact ⟨changed, runs.1, runs.2, fun w hw => (both_histories_metric_license a s I z F μ J H law w hw).1⟩

end AASC.SMOriginalLiveOrder160

#check AASC.SMOriginalLiveOrder160.liveRaw
#print axioms AASC.SMOriginalLiveOrder160.liveRaw
#check AASC.SMOriginalLiveOrder160.live_order_kernel_guards
#print axioms AASC.SMOriginalLiveOrder160.live_order_kernel_guards
#check AASC.SMOriginalLiveOrder160.live_order_metric_raw_runs
#print axioms AASC.SMOriginalLiveOrder160.live_order_metric_raw_runs
#check AASC.SMOriginalLiveOrder160.live_order_histories_qualified
#print axioms AASC.SMOriginalLiveOrder160.live_order_histories_qualified
#check AASC.SMOriginalLiveOrder160.live_order_original_role_paths
#print axioms AASC.SMOriginalLiveOrder160.live_order_original_role_paths
#check AASC.SMOriginalLiveOrder160.live_order_outer_failures
#print axioms AASC.SMOriginalLiveOrder160.live_order_outer_failures
#check AASC.SMOriginalLiveOrder160.live_local_order_family
#print axioms AASC.SMOriginalLiveOrder160.live_local_order_family
#check AASC.SMOriginalLiveOrder160.neutral_original_word_replay
#print axioms AASC.SMOriginalLiveOrder160.neutral_original_word_replay
#check AASC.SMOriginalLiveOrder160.neutral_history_append_run
#print axioms AASC.SMOriginalLiveOrder160.neutral_history_append_run
#check AASC.SMOriginalLiveOrder160.admitted_endpoint_history_license
#print axioms AASC.SMOriginalLiveOrder160.admitted_endpoint_history_license
#check AASC.SMOriginalLiveOrder160.orderedNeutral
#print axioms AASC.SMOriginalLiveOrder160.orderedNeutral
#check AASC.SMOriginalLiveOrder160.live_neutral_order_runs
#print axioms AASC.SMOriginalLiveOrder160.live_neutral_order_runs
#check AASC.SMOriginalLiveOrder160.ordered_neutral_gate
#print axioms AASC.SMOriginalLiveOrder160.ordered_neutral_gate
#check AASC.SMOriginalLiveOrder160.both_histories_metric_license
#print axioms AASC.SMOriginalLiveOrder160.both_histories_metric_license
#check AASC.SMOriginalLiveOrder160.both_failed_histories_keep_rejection
#print axioms AASC.SMOriginalLiveOrder160.both_failed_histories_keep_rejection
#check AASC.SMOriginalLiveOrder160.ordered_network_ports
#print axioms AASC.SMOriginalLiveOrder160.ordered_network_ports
#check AASC.SMOriginalLiveOrder160.ordered_instrument_domains
#print axioms AASC.SMOriginalLiveOrder160.ordered_instrument_domains
#check AASC.SMOriginalLiveOrder160.ordered_instrument_readback
#print axioms AASC.SMOriginalLiveOrder160.ordered_instrument_readback
#check AASC.SMOriginalLiveOrder160.ordered_joint_certificates
#print axioms AASC.SMOriginalLiveOrder160.ordered_joint_certificates
#check AASC.SMOriginalLiveOrder160.liveMetricDirection
#print axioms AASC.SMOriginalLiveOrder160.liveMetricDirection
#check AASC.SMOriginalLiveOrder160.live_metric_direction_at_origin
#print axioms AASC.SMOriginalLiveOrder160.live_metric_direction_at_origin
#check AASC.SMOriginalLiveOrder160.live_metric_curve_time_component
#print axioms AASC.SMOriginalLiveOrder160.live_metric_curve_time_component
#check AASC.SMOriginalLiveOrder160.positive_live_metric_target
#print axioms AASC.SMOriginalLiveOrder160.positive_live_metric_target
#check AASC.SMOriginalLiveOrder160.nonzero_deformation_both_ordered_histories
#print axioms AASC.SMOriginalLiveOrder160.nonzero_deformation_both_ordered_histories
