import SSMOriginalRadialWords198

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialMetric199

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource SSMOriginalReceivingNeutralHistories
open AASC.SMOriginalRadialContext197 AASC.SMOriginalRadialHilbert196
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference

attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "X" => SameEHSource a s U n I
local notation "project" => (neutralToRaw a s U n I ∘ SameEHSource.original)

theorem original_mixed_run_and_first_failure (word : List (SourceOperation U n)) (x : X) :
    (SSMOriginalCurrentLawSource.run a s U n I word x).map project =
        runWord a s U n I word (project x) ∧
      SSMOriginalCurrentLawSource.firstFailure a s U n I word x =
        sourceFirstFailure a s U n I word (project x) := by
  have endpoint := congrArg (Option.map (neutralToRaw a s U n I))
    (SSMOriginalCurrentLawSource.actual_all_word_original_square a s U n I word x)
  refine ⟨?_, ?_⟩
  · rw [Option.map_map, actual_neutral_word_raw_square] at endpoint
    exact endpoint
  · rw [SSMOriginalCurrentLawSource.actual_exact_original_first_failure,
      actual_neutral_first_failure_raw_square]
    rfl

theorem original_optional_metric_update (K : MetricSourceProbe U) (x : X) :
    let old := retractStage4Context a s U n I x
    let update := SSMOriginalCurrentLawSource.execute a s U n I (.varyMetric K) x
    (update.map (retractStage4Context a s U n I) =
      (if valid : old.data.metric.val + K ∈ wickOriginalMetricNeighborhood U then
        some {old with data := {old.data with metric := ⟨_, valid⟩}}
      else none)) ∧
    (update.map (sameEHMetric a s U n I) =
      (if old.data.metric.val + K ∈ wickOriginalMetricNeighborhood U then
        some (originalEHActMetric (old.data.metric.val + K) x.point)
      else none)) := by
  classical
  intro old update
  have step := congrArg (Option.map (neutralToRaw a s U n I))
    (SSMOriginalCurrentLawSource.actual_partial_original_square a s U n I (.varyMetric K) x)
  rw [Option.map_map, neutral_operation_exact_raw_square] at step
  have oldStep := congrArg (Option.map
    (fun y : RawDiagramSource a s U n I => y.old)) step
  have metricStep := congrArg (Option.map
    (fun y : RawDiagramSource a s U n I => currentMetric a s U n I y x.point)) step
  simp only [Option.map_map] at oldStep metricStep
  have rawUpdate : AASCKleinGordon.StructuralSM.RetainedSource.execute
      a s U n I (.varyMetric K) (neutralToRaw a s U n I x.original) =
      (if valid : old.data.metric.val + K ∈ wickOriginalMetricNeighborhood U then
        some { project x with old := {old with data := {old.data with metric := ⟨_, valid⟩}} }
      else none) := rfl
  rw [rawUpdate] at oldStep metricStep
  constructor
  · change update.map (retractStage4Context a s U n I) = _
    by_cases valid : old.data.metric.val + K ∈ wickOriginalMetricNeighborhood U
    · simpa only [dif_pos valid, Option.map_some] using oldStep
    · simpa only [dif_neg valid, Option.map_none] using oldStep
  · have hmetric : update.map (sameEHMetric a s U n I) = update.map
        (fun y => currentMetric a s U n I (project y) x.point) := by
      cases h : update with
      | none => rfl
      | some y =>
        have point := (SSMOriginalCurrentLawSource.actual_formed_operands_retained
          a s U n I (.varyMetric K) x y h).1
        exact congrArg some
          (congrArg (currentMetric a s U n I (neutralToRaw a s U n I y.original)) point)
    rw [hmetric]
    by_cases valid : old.data.metric.val + K ∈ wickOriginalMetricNeighborhood U
    · simpa only [dif_pos valid, if_pos valid, Option.map_some, currentMetric] using metricStep
    · simpa only [dif_neg valid, if_neg valid, Option.map_none] using metricStep

theorem radial_mixed_metric_density_and_failure
    (law : LocalLaw.LocalLawParameters) (x : X)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (zeroGauge : formedRawHiggsConnection x.point x.connection = 0)
    (word : List (SourceOperation U n)) :
    let start := radialHistory a s U n I law x u hu τ
    let h := SSMOriginalCurrentLawSource.append a s U n I start word
    let y := project start.original
    let result := runWord a s U n I word y
    SSMOriginalCurrentLawCanonical.actualMetric a s U n I h =
        result.map (currentMetric a s U n I) ∧
      SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h (.original .higgsDensity) =
        result.map (fun endRaw =>
          radialDensityAtMetric (currentMetric a s U n I endRaw x.point) law x.point u hu τ) ∧
      SSMOriginalCurrentLawCanonical.historyFirstFailure a s U n I h =
        sourceFirstFailure a s U n I word y := by
  intro start h y result
  have ⟨retained, failure⟩ := original_mixed_run_and_first_failure a s U n I word start.original
  change (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map project = result at retained
  refine ⟨?_, ?_, failure⟩
  · unfold SSMOriginalCurrentLawCanonical.actualMetric
    rw [← retained, Option.map_map]
    rfl
  · have densityAtOriginal :
        ∀ z : NeutralSource a s U n I,
          sameEHHiggsDensity a s U n I law
              (SSMOriginalCurrentLawSource.replaceOriginal a s U n I start.original z) =
            radialDensityAtMetric (currentMetric a s U n I (neutralToRaw a s U n I z) x.point)
              law x.point u hu τ := by
      intro z
      change fullHiggsDensity _ law.higgsLambda law.higgsV
        (formedRawHiggsConnection x.point x.connection) _ _ =
          fullHiggsDensity _ law.higgsLambda law.higgsV 0 _ _
      rw [zeroGauge]
      rfl
    change (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map
      (sameEHHiggsDensity a s U n I law) = _
    rw [← retained, SSMOriginalCurrentLawSource.actual_run_is_original_run]
    simp only [Option.map_map]
    cases neutralRun a s U n I h.program h.original.original with
    | none => rfl
    | some z => exact congrArg some (densityAtOriginal z)

theorem radial_mixed_metric_licence_exact
    (law : LocalLaw.LocalLawParameters) (x : X)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (hu : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (word : List (SourceOperation U n)) (metric : Option MetricField) :
    let start := radialHistory a s U n I law x u hu τ
    let h := SSMOriginalCurrentLawSource.append a s U n I start word
    let y := project start.original
    constructedLicensing (SSMOriginalCurrentLawCanonical.task a s U n I law) h metric ↔
      ∃ endpoint, runWord a s U n I word y = some endpoint ∧
        metric = some (currentMetric a s U n I endpoint) := by
  intro start h y
  have ⟨retained, failure⟩ := original_mixed_run_and_first_failure a s U n I word start.original
  change (SSMOriginalCurrentLawSource.run a s U n I h.program h.original).map project =
    runWord a s U n I word y at retained
  change SSMOriginalCurrentLawSource.firstFailure a s U n I h.program h.original =
    sourceFirstFailure a s U n I word y at failure
  have metricSquare : SSMOriginalCurrentLawCanonical.actualMetric a s U n I h =
      (runWord a s U n I word y).map (currentMetric a s U n I) := by
    unfold SSMOriginalCurrentLawCanonical.actualMetric
    rw [← retained, Option.map_map]
    rfl
  rw [SSMOriginalCurrentLawCanonical.canonical_license_exact_original_metric_projection]
  unfold SSMOriginalCurrentLawSource.historyGate
  rw [failure, metricSquare, no_failure_iff_run_some]
  change (neutralSourceGate a s U n I x.original ∧
    (∃ endpoint, runWord a s U n I word y = some endpoint)) ∧
    metric = (runWord a s U n I word y).map (currentMetric a s U n I) ↔ _
  constructor
  · rintro ⟨⟨_, endpoint, reached⟩, value⟩
    exact ⟨endpoint, reached, by simpa only [reached, Option.map_some] using value⟩
  · rintro ⟨endpoint, reached, value⟩
    exact ⟨⟨gate, endpoint, reached⟩, by simpa only [reached, Option.map_some] using value⟩

end AASC.SMOriginalRadialMetric199

#check AASC.SMOriginalRadialMetric199.original_mixed_run_and_first_failure
#print axioms AASC.SMOriginalRadialMetric199.original_mixed_run_and_first_failure
#check AASC.SMOriginalRadialMetric199.original_optional_metric_update
#print axioms AASC.SMOriginalRadialMetric199.original_optional_metric_update
#check AASC.SMOriginalRadialMetric199.radial_mixed_metric_density_and_failure
#print axioms AASC.SMOriginalRadialMetric199.radial_mixed_metric_density_and_failure
#check AASC.SMOriginalRadialMetric199.radial_mixed_metric_licence_exact
#print axioms AASC.SMOriginalRadialMetric199.radial_mixed_metric_licence_exact
