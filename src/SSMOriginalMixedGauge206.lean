import SSMOriginalMixedContext205

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalMixedGauge206
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.CommonBosonicJet
open AASCKleinGordon.StructuralSM.CommonBosonicDensity
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions
open SSMOriginalReceivingNeutralHistories
open AASC.SMOriginalMixedContext205

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

def gaugeHistory (g : GlobalPhysicalGaugeFunction) (h : History a s U n I) :
    History a s U n I :=
  ⟨changeBosonicSource a s U n I g h.original, h.program⟩

theorem original_mixed_gauge_endpoint
    (g : GlobalPhysicalGaugeFunction) (w : Word U n) (x : Source a s U n I) :
    run a s U n I w (changeBosonicSource a s U n I g x) =
      (run a s U n I w x).map (changeBosonicSource a s U n I g) := by
  rw [actual_run_is_original_run, actual_run_is_original_run a s U n I w x]
  rw [actual_literal_original_source_preserved]
  cases neutralRun a s U n I w x.original <;> rfl

theorem registered_common_gauge_covariance
    (law : LocalLaw.LocalLawParameters) (g : GlobalPhysicalGaugeFunction)
    (h : History a s U n I) :
    let changed := gaugeHistory a s U n I g h
    (SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law changed
      (.original .commonPolynomial)).map (commonSmoothAction I h.original.point g) =
      SSMOriginalCurrentLawCanonical.actualAnswers a s U n I law h
        (.original .commonPolynomial) ∧
    SSMOriginalCurrentLawCanonical.historyFirstFailure a s U n I changed =
      SSMOriginalCurrentLawCanonical.historyFirstFailure a s U n I h ∧
    (historyGate a s U n I changed ↔ historyGate a s U n I h) := by
  intro changed
  have failure : firstFailure a s U n I h.program (changeBosonicSource a s U n I g h.original) =
      firstFailure a s U n I h.program h.original := by
    rw [actual_exact_original_first_failure, actual_exact_original_first_failure a s U n I
      h.program h.original]
    rfl
  refine ⟨?_, failure, ?_⟩
  · change ((run a s U n I h.program (changeBosonicSource a s U n I g h.original)).map
      (commonSameEHLocalLaw a s U n I law)).map (commonSmoothAction I h.original.point g) =
      (run a s U n I h.program h.original).map (commonSameEHLocalLaw a s U n I law)
    rw [original_mixed_gauge_endpoint, actual_run_is_original_run]
    cases neutralRun a s U n I h.program h.original.original with
    | none => rfl
    | some y =>
      exact congrArg some (actual_common_same_eh_local_law_covariance a s U n I law g
        (replaceOriginal a s U n I h.original y))
  · change (_ ∧ firstFailure a s U n I h.program (changeBosonicSource a s U n I g h.original) = none) ↔
      (_ ∧ firstFailure a s U n I h.program h.original = none)
    rw [failure]
    rfl

theorem mixed_context_common_gauge_covariance
    (law : LocalLaw.LocalLawParameters) (g : GlobalPhysicalGaugeFunction)
    (h : History a s U n I) (extra : Word U n) :
    let w := h.program ++ extra
    let q : CompleteQuestion U n I := .original .commonPolynomial
    let left := completeObserve a s U n I law h.original (afterWord w q)
    let right := completeObserve a s U n I law (changeBosonicSource a s U n I g h.original)
      (afterWord w q)
    (contextEndpoint a s q w right).map (commonSmoothAction I h.original.point g) =
      contextEndpoint a s q w left ∧
      contextFirstFailure a s q w right = contextFirstFailure a s q w left := by
  intro w q left right
  have original := registered_mixed_context_exact a s law h extra q
  have changed := registered_mixed_context_exact a s law (gaugeHistory a s U n I g h) extra q
  have cov := registered_common_gauge_covariance a s U n I law g (append a s U n I h extra)
  constructor
  · exact (congrArg (Option.map (commonSmoothAction I h.original.point g)) changed.1).trans
      (cov.1.trans original.1.symm)
  · exact changed.2.1.trans original.2.1.symm

end AASC.SMOriginalMixedGauge206

#check AASC.SMOriginalMixedGauge206.gaugeHistory
#print axioms AASC.SMOriginalMixedGauge206.gaugeHistory
#check AASC.SMOriginalMixedGauge206.original_mixed_gauge_endpoint
#print axioms AASC.SMOriginalMixedGauge206.original_mixed_gauge_endpoint
#check AASC.SMOriginalMixedGauge206.registered_common_gauge_covariance
#print axioms AASC.SMOriginalMixedGauge206.registered_common_gauge_covariance
#check AASC.SMOriginalMixedGauge206.mixed_context_common_gauge_covariance
#print axioms AASC.SMOriginalMixedGauge206.mixed_context_common_gauge_covariance
