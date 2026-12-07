import SSMOriginalLiveOrder160Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


namespace AASC.SMOriginalFullField161

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.PhysicalOperative AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon.StructuralSM.NativeOrderDeformation
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission SSMOriginalSourceRawProfile
open SSMOriginalReceivingRawResponseGrammar
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158 AASC.SMOriginalJointLedger159
open AASC.SMOriginalLiveOrder160

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]

/-- Replay the original retained primitive on the whole function source with
    that same base. The source supplies the point, domain proof, potential and cargo. -/
theorem full_legacy_raw_step (X : RawFormedFieldSource a s ⊤ 1 I)
    (x : RawDiagramSource a s ⊤ 1 I) (same : fromRetained a s ⊤ 1 x = X.base)
    (op : SourceOperation ⊤ 1) :
    rawFieldExecute a s ⊤ 1 I (.legacy op) X =
      (RetainedSource.execute a s ⊤ 1 I op x).map
        (fun y => {X with base := fromRetained a s ⊤ 1 y}) := by
  change (baseStep a s ⊤ 1 op X.base).map _ = _
  rw [← same, actual_original_primitive_square]
  simp only [Option.map_map, Function.comp_def]

theorem full_legacy_raw_run (X : RawFormedFieldSource a s ⊤ 1 I)
    (x : RawDiagramSource a s ⊤ 1 I) (same : fromRetained a s ⊤ 1 x = X.base)
    (w : List (SourceOperation ⊤ 1)) :
    rawFieldRun a s ⊤ 1 I (w.map RawFieldOperation.legacy) X =
      (runWord a s ⊤ 1 I w x).map (fun y => {X with base := fromRetained a s ⊤ 1 y}) := by
  induction w generalizing X x with
  | nil =>
    change some X = some {X with base := fromRetained a s ⊤ 1 x}
    rw [same]
  | cons op rest ih =>
    cases result : RetainedSource.execute a s ⊤ 1 I op x with
    | none =>
      simp only [List.map_cons, rawFieldRun, full_legacy_raw_step a s I X x same op,
        runWord, result, Option.map_none, Option.bind_none]
    | some y =>
      let Y : RawFormedFieldSource a s ⊤ 1 I := {X with base := fromRetained a s ⊤ 1 y}
      have step : rawFieldExecute a s ⊤ 1 I (.legacy op) X = some Y := by
        rw [full_legacy_raw_step a s I X x same op, result, Option.map_some]
      simpa only [List.map_cons, rawFieldRun, step, runWord, result, Option.bind_some] using
        (ih Y y rfl)

theorem full_legacy_failure (X : RawFormedFieldSource a s ⊤ 1 I)
    (x : RawDiagramSource a s ⊤ 1 I) (same : fromRetained a s ⊤ 1 x = X.base)
    (w : List (SourceOperation ⊤ 1)) :
    rawFieldFailure a s ⊤ 1 I (w.map RawFieldOperation.legacy) X = sourceFirstFailure a s ⊤ 1 I w x := by
  induction w generalizing X x with
  | nil => rfl
  | cons op rest ih =>
    cases result : RetainedSource.execute a s ⊤ 1 I op x with
    | none =>
      simp only [List.map_cons, rawFieldFailure, full_legacy_raw_step a s I X x same op,
        sourceFirstFailure, result, Option.map_none]
    | some y =>
      let Y : RawFormedFieldSource a s ⊤ 1 I := {X with base := fromRetained a s ⊤ 1 y}
      have step : rawFieldExecute a s ⊤ 1 I (.legacy op) X = some Y := by
        rw [full_legacy_raw_step a s I X x same op, result, Option.map_some]
      simpa only [List.map_cons, rawFieldFailure, step, sourceFirstFailure, result] using
        (congrArg (Option.map Nat.succ) (ih Y y rfl))

variable (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
  (J : Opens CoordinatePoint) (H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint))

local notation "fieldStart" => cutSource J (instrumentSource a s I z F μ)
local notation "retainedStart" => liveRaw a s I z F μ J
local notation "mode₁" => SSMOriginalSourceConcretePreparedWitness.mode

/-- Endpoint of the original two calls with the entire pre-dispatch source retained. -/
def fullFinal : RawFormedFieldSource a s ⊤ 1 I :=
  let y := retarget a s ⊤ 1 I (afterOrder a s ⊤ 1 I retainedStart mode₁ 1) H
  {fieldStart with base := fromRetained a s ⊤ 1 y}

/-- The first gate is original native standing and the original annihilation guard;
    the deformation gate tests the sum at the current metric, including after order. -/
theorem original_full_dispatch_guards :
    let i := afterOrder a s ⊤ 1 I retainedStart mode₁ 1
    let h := retarget a s ⊤ 1 I retainedStart H
    let K := metricJump a s ⊤ 1 I retainedStart H
    baseGate a s ⊤ 1 (fieldStart).base ∧
    (NativeUseGate a (fieldStart).base.native ∧ NativeGuard a (fieldStart).base.native (annihilationWord mode₁ 1)) ∧
    (fieldStart).base.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood ⊤ ∧
    (NativeUseGate a h.native ∧ NativeGuard a h.native (annihilationWord mode₁ 1)) ∧
    i.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood ⊤ := by
  have guards := live_order_kernel_guards a s I z F μ J
  have native := (actual_native_order_guard_square a mode₁ 1 (retainedStart).native
    guards.2.1.1).mpr guards.2.2.1
  have metric := actual_target_jump_reaches_admitted_operand a s ⊤ 1 I retainedStart H
  have inside : (retainedStart).old.data.metric.val + metricJump a s ⊤ 1 I retainedStart H
      ∈ wickOriginalMetricNeighborhood ⊤ := metric.symm ▸ H.property
  exact ⟨guards.2.1,⟨guards.2.1.1,native⟩,inside,⟨guards.2.1.1,native⟩,inside⟩

/-- Every edge uses the original full-field partial evaluator, at its own
    intermediate base, on the fixed two-site preparation. -/
theorem original_full_dispatch_edges :
    let X := fieldStart
    let x := retainedStart
    let O : SourceOperation ⊤ 1 := .native (annihilationWord mode₁ 1)
    let D : SourceOperation ⊤ 1 := .varyMetric (metricJump a s ⊤ 1 I x H)
    let i := afterOrder a s ⊤ 1 I x mode₁ 1
    let h := retarget a s ⊤ 1 I x H
    let X₁ := {X with base := fromRetained a s ⊤ 1 i}
    let X₂ := {X with base := fromRetained a s ⊤ 1 h}
    let Z := fullFinal a s I z F μ J H
    rawFieldExecute a s ⊤ 1 I (.legacy O) X = some X₁ ∧
    rawFieldExecute a s ⊤ 1 I (.legacy D) X₁ = some Z ∧
    rawFieldExecute a s ⊤ 1 I (.legacy D) X = some X₂ ∧
    rawFieldExecute a s ⊤ 1 I (.legacy O) X₂ = some Z := by
  intro X x O D i h X₁ X₂ Z
  have guards := live_order_kernel_guards a s I z F μ J
  have call₁ : RetainedSource.execute a s ⊤ 1 I O x = some i :=
    actual_order_step a s ⊤ 1 I x mode₁ 1 guards.2.1.1 guards.2.2.1
  have call₂ : RetainedSource.execute a s ⊤ 1 I D i = some (retarget a s ⊤ 1 I i H) :=
    actual_metric_target_step a s ⊤ 1 I i H
  have call₃ : RetainedSource.execute a s ⊤ 1 I D x = some h :=
    actual_metric_target_step a s ⊤ 1 I x H
  have call₄ : RetainedSource.execute a s ⊤ 1 I O h = some (retarget a s ⊤ 1 I i H) :=
    actual_order_step a s ⊤ 1 I h mode₁ 1 guards.2.1.1 guards.2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [full_legacy_raw_step a s I X x rfl O, call₁, Option.map_some]
  · rw [full_legacy_raw_step a s I X₁ i rfl D, call₂, Option.map_some]
    rfl
  · rw [full_legacy_raw_step a s I X x rfl D, call₃, Option.map_some]
  · rw [full_legacy_raw_step a s I X₂ h rfl O, call₄, Option.map_some]
    rfl

/-- Positive results on the existing original full-field program runner. -/
theorem original_full_ordered_runs :
    let x := retainedStart
    let X := fieldStart
    let Z := fullFinal a s I z F μ J H
    rawFieldRun a s ⊤ 1 I ((orderFirst a s ⊤ 1 I x H mode₁ 1).map RawFieldOperation.legacy) X = some Z ∧
    rawFieldRun a s ⊤ 1 I ((metricFirst a s ⊤ 1 I x H mode₁ 1).map RawFieldOperation.legacy) X = some Z := by
  intro x X Z
  have raw := live_order_metric_raw_runs a s I z F μ J H
  constructor
  · rw [full_legacy_raw_run a s I X x rfl,raw.1,Option.map_some]
    rfl
  · rw [full_legacy_raw_run a s I X x rfl,raw.2,Option.map_some]
    rfl

/-- Full pre-projection fields, together with the original neutral interpretation
    and its installed metric at the reached source. -/
theorem original_full_ordered_retention :
    let X := fieldStart
    let Z := fullFinal a s I z F μ J H
    Z.point = X.point ∧ HEq Z.originalPoint X.originalPoint ∧ HEq Z.potential X.potential ∧
    Z.neutralCargo = X.neutralCargo ∧
    (fieldProjection a s ⊤ 1 I Z).response = (fieldProjection a s ⊤ 1 I X).response ∧
    AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I Z = orderedNeutral a s I z F μ J H ∧
    Z.base.old.data.metric = H ∧ Z.base.old.data.region = X.base.old.data.region ∧
    Z.base.old.data.schedule = [protocolRequest] :=
  ⟨rfl,HEq.rfl,HEq.rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The higher-order failure occurs at its own place on the original full-field runner. -/
theorem original_full_order_two_failures :
    let x := retainedStart
    let X := fieldStart
    rawFieldFailure a s ⊤ 1 I ((orderFirst a s ⊤ 1 I x H mode₁ 2).map RawFieldOperation.legacy) X = some 0 ∧
    rawFieldFailure a s ⊤ 1 I ((metricFirst a s ⊤ 1 I x H mode₁ 2).map RawFieldOperation.legacy) X = some 1 := by
  intro x X
  have guards := live_order_kernel_guards a s I z F μ J
  have failures := actual_failed_order_keeps_different_outer_occurrence_indices a s ⊤ 1 I
    x H mode₁ 2 guards.2.1.1 guards.2.2.2
  exact ⟨(full_legacy_failure a s I X x rfl _).trans failures.1,
    (full_legacy_failure a s I X x rfl _).trans failures.2⟩

end AASC.SMOriginalFullField161

namespace AASC.SMOriginalFullField161

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

/-- The original legacy call reads the base; the original gauge changes the
    pointed potential. Their operations commute on the full optional return. -/
theorem full_legacy_step_gauge (g : GlobalPhysicalGaugeFunction) (op : SourceOperation Ω n)
    (x : RawFormedFieldSource a s Ω n I) :
    rawFieldExecute a s Ω n I (.legacy op) (rawFieldGauge a s Ω n I g x) =
      (rawFieldExecute a s Ω n I (.legacy op) x).map (rawFieldGauge a s Ω n I g) := by
  change (baseStep a s Ω n op x.base).map (fun b => {rawFieldGauge a s Ω n I g x with base := b}) =
    ((baseStep a s Ω n op x.base).map (fun b => {x with base := b})).map (rawFieldGauge a s Ω n I g)
  cases baseStep a s Ω n op x.base <;> rfl

/-- Every finite word of original legacy operations commutes with the
    original gauge action, including histories that fail at a prefix. -/
theorem full_legacy_run_gauge (g : GlobalPhysicalGaugeFunction) (w : List (SourceOperation Ω n))
    (x : RawFormedFieldSource a s Ω n I) :
    rawFieldRun a s Ω n I (w.map RawFieldOperation.legacy) (rawFieldGauge a s Ω n I g x) =
      (rawFieldRun a s Ω n I (w.map RawFieldOperation.legacy) x).map (rawFieldGauge a s Ω n I g) := by
  induction w generalizing x with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, rawFieldRun, full_legacy_step_gauge]
    cases step : rawFieldExecute a s Ω n I (.legacy op) x with
    | none => rfl
    | some y => exact ih y

end AASC.SMOriginalFullField161

namespace AASC.SMOriginalFullField161

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.SourceOrderMetric AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon.OperationalSR AASC.KernelReference
open AASCMetricityOriginalAssembly SSMOriginalReceivingNeutralHistories
open SSMOriginalReceivingRawResponseGrammar
open AASC.SMOriginalSpatial145 AASC.SMOriginalBoundaryOccupation158 AASC.SMOriginalJointLedger159
open AASC.SMOriginalLiveOrder160

variable (a : Parameters) (s : ℝ) (I : Type) [Fintype I] [DecidableEq I]

/-- A successful self-loop of the original network retains its entire pointed field source. -/
theorem full_network_self_loop (X : RawFormedFieldSource a s ⊤ 1 I) (op : NetworkOperation 1)
    (step : networkOperation a s ⊤ 1 op X.base.old = some X.base.old) :
    rawFieldExecute a s ⊤ 1 I (.legacy (.old op)) X = some X := by
  simp only [rawFieldExecute, baseStep, step, Option.map_some]

/-- The marked physical preparation has one proper cut on which each warranted
    instrument acts on the very full successor returned by either original word. -/
theorem instruments_at_reached_full_field
    (z : EdgePhases I) (F : OriginalFamilyBasis I) (μ : {r : ℝ // 0 < r})
    (law : LocalLaw.LocalLawParameters) :
    let marked := instrumentSource a s I z F μ
    ∃ (J : Opens CoordinatePoint) (q : CoordinatePoint), marked.point ∈ J ∧
      q 0 = marked.point 0 ∧ srEventCoordinates.symm q ∈ marked.base.old.data.region ∧
      srEventCoordinates.symm q ∉ (cutSource J marked).base.old.data.region ∧
      ∀ H : AdmittedMetricTarget (⊤ : Opens CoordinatePoint),
        let X := cutSource J marked
        let x := liveRaw a s I z F μ J
        let Y := fullFinal a s I z F μ J H
        let m := SSMOriginalSourceConcretePreparedWitness.mode
        let query : MeasuringQuery := ⟨Y.base.old.data.frame,Y.base.old.data.origin,2⟩
        rawFieldRun a s ⊤ 1 I ((orderFirst a s ⊤ 1 I x H m 1).map RawFieldOperation.legacy) X = some Y ∧
        rawFieldRun a s ⊤ 1 I ((metricFirst a s ⊤ 1 I x H m 1).map RawFieldOperation.legacy) X = some Y ∧
        ∀ op : NetworkOperation 1,
          op = .certifyRadar 0 2 ∨ op = .certifyRuler 0 1 2 ∨ op = .certifyMeasuring query 0 1 →
          (networkTask a s ⊤ 1).contOriginalWarrant Y.base.old op Y.base.old ∧
          rawFieldExecute a s ⊤ 1 I (.legacy (.old op)) Y = some Y ∧
          constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s ⊤ 1 I law)
            (⟨AASC.SMOriginalNetworkInterface147.currentNeutral a s ⊤ 1 I Y,[.old op]⟩ :
              NeutralHistory a s ⊤ 1 I) (some (originalEHActMetric H.val)) := by
  intro marked
  obtain ⟨J,q,inside,clock,oldEvent,cutEvent,warrants⟩ :=
    ordered_joint_certificates a s I z F μ law
  refine ⟨J,q,inside,clock,oldEvent,cutEvent,?_⟩
  intro H X x Y m query
  have reach := original_full_ordered_runs a s I z F μ J H
  refine ⟨reach.1,reach.2,?_⟩
  intro op allowed
  have warrant : (networkTask a s ⊤ 1).contOriginalWarrant Y.base.old op Y.base.old :=
    (warrants H op allowed).1
  exact ⟨warrant,full_network_self_loop a s I Y op warrant.1,(warrants H op allowed).2.1⟩

end AASC.SMOriginalFullField161

#check AASC.SMOriginalFullField161.full_legacy_raw_step
#print axioms AASC.SMOriginalFullField161.full_legacy_raw_step
#check AASC.SMOriginalFullField161.full_legacy_raw_run
#print axioms AASC.SMOriginalFullField161.full_legacy_raw_run
#check AASC.SMOriginalFullField161.full_legacy_failure
#print axioms AASC.SMOriginalFullField161.full_legacy_failure
#check AASC.SMOriginalFullField161.fullFinal
#print axioms AASC.SMOriginalFullField161.fullFinal
#check AASC.SMOriginalFullField161.original_full_dispatch_guards
#print axioms AASC.SMOriginalFullField161.original_full_dispatch_guards
#check AASC.SMOriginalFullField161.original_full_dispatch_edges
#print axioms AASC.SMOriginalFullField161.original_full_dispatch_edges
#check AASC.SMOriginalFullField161.original_full_ordered_runs
#print axioms AASC.SMOriginalFullField161.original_full_ordered_runs
#check AASC.SMOriginalFullField161.original_full_ordered_retention
#print axioms AASC.SMOriginalFullField161.original_full_ordered_retention
#check AASC.SMOriginalFullField161.original_full_order_two_failures
#print axioms AASC.SMOriginalFullField161.original_full_order_two_failures
#check AASC.SMOriginalFullField161.full_legacy_step_gauge
#print axioms AASC.SMOriginalFullField161.full_legacy_step_gauge
#check AASC.SMOriginalFullField161.full_legacy_run_gauge
#print axioms AASC.SMOriginalFullField161.full_legacy_run_gauge
#check AASC.SMOriginalFullField161.full_network_self_loop
#print axioms AASC.SMOriginalFullField161.full_network_self_loop
#check AASC.SMOriginalFullField161.instruments_at_reached_full_field
#print axioms AASC.SMOriginalFullField161.instruments_at_reached_full_field
