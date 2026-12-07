import SSMSourceOrderMetricSquare
import SSMOriginalReceivingRetainedPhaseObservations
import SSMOriginalReceivingR4HistoryComparison

/-! Receive the actually computed order/deformation square through the existing
whole-source interpreter into positive ORIGINAL history-role paths. Neither an
original-path certificate nor a full Word/Wdef/bridge predicate is input. Both
ordered programs, initial source and actual failed occurrence positions remain
retained. The shared current endpoint is not an equality of ordered histories.
This supplies the indicated original sufficient-role receiving component; the
full physical SR7/MGN slot refinement remains a separate forward theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.SourceOrderOriginal
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM RetainedSource SourceOrderMetric NativeOrderDeformation
open AASCKleinGordon.CanonicalLicensing.SRIntegration AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
open SSMOriginalReceivingRetainedPhaseInterpreter SSMOriginalReceivingRetainedPhaseObservations
open SSMOriginalReceivingR3HistoryBoundary SSMOriginalReceivingR4HistoryComparison
open scoped SchwartzMap
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def orderFirst (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) : List (SourceOperation Ω n) :=
  [.native (annihilationWord mode k),.varyMetric (metricJump a s Ω n I x target)]

def metricFirst (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) : List (SourceOperation Ω n) :=
  [.varyMetric (metricJump a s Ω n I x target),.native (annihilationWord mode k)]

theorem actual_interpreted_ordered_programs_are_distinct
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    word a Ω n (orderFirst a s Ω n I x target mode k) ≠
      word a Ω n (metricFirst a s Ω n I x target mode k) := by
  simp only [word,orderFirst,metricFirst,List.map_cons,List.map_nil,primitive]
  intro same
  cases same

theorem actual_registered_complete_source_quotient_square
    (law : LocalLaw.LocalLawParameters) (x : RawDiagramSource a s Ω n I)
    (target : AdmittedMetricTarget Ω) (mode : 𝓢(Momentum,ℂ)) (k : ℕ)
    (positive : NativeUseGate a x.native)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    (receiverOperation a s Ω n I law (.native (annihilationWord mode k))
      (present a s Ω n I law x)).bind
        (receiverOperation a s Ω n I law (.varyMetric (metricJump a s Ω n I x target))) =
    (receiverOperation a s Ω n I law (.varyMetric (metricJump a s Ω n I x target))
      (present a s Ω n I law x)).bind
        (receiverOperation a s Ω n I law (.native (annihilationWord mode k))) := by
  have native := actual_order_step a s Ω n I x mode k positive outside
  have metric := actual_metric_target_step a s Ω n I x target
  have metricAfter : execute a s Ω n I (.varyMetric (metricJump a s Ω n I x target))
      (afterOrder a s Ω n I x mode k) =
      some (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) :=
    actual_metric_target_step a s Ω n I (afterOrder a s Ω n I x mode k) target
  have nativeAfter : execute a s Ω n I (.native (annihilationWord mode k))
      (retarget a s Ω n I x target) =
      some (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) :=
    actual_order_step a s Ω n I (retarget a s Ω n I x target) mode k positive outside
  simp only [receiver_operation_square,native,metric,metricAfter,nativeAfter,
    Option.map_some,Option.bind_some]

theorem actual_both_same_original_mixed_histories_are_qualified
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : sourceGate a s Ω n I x)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    historyGate a s Ω n I ⟨x,orderFirst a s Ω n I x target mode k⟩ ∧
      historyGate a s Ω n I ⟨x,metricFirst a s Ω n I x target mode k⟩ := by
  have square := actual_partial_order_metric_square a s Ω n I x target mode k positive.1 outside
  exact ⟨⟨positive,(no_failure_iff_run_some a s Ω n I _ _).mpr ⟨_,square.1⟩⟩,
    ⟨positive,(no_failure_iff_run_some a s Ω n I _ _).mpr ⟨_,square.2⟩⟩⟩

def receiveComputedHistory (u : FockHilbert a) (h : MixedHistory a s Ω n I)
    (qualified : historyGate a s Ω n I h) :
    Witness a s Ω n (Cargo I) (embed a s Ω n I u h.original)
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u h.original) [])
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u h.original) (word a Ω n h.program)) where
  word := word a Ω n h.program
  target := rfl
  admitted := by
    change decide (SSMOriginalReceivingPhaseHistories.historyGate a s Ω n (Cargo I)
      ⟨embed a s Ω n I u h.original,word a Ω n h.program ++ []⟩) = true
    apply decide_eq_true_iff.mpr
    simpa only [List.append_nil] using
      (actual_original_history_gate_square a s Ω n I u h).mpr qualified

theorem actual_order_deformation_constructs_original_witnesses
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : sourceGate a s Ω n I x)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    Nonempty (Witness a s Ω n (Cargo I) (embed a s Ω n I u x)
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x) [])
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x)
        (word a Ω n (orderFirst a s Ω n I x target mode k)))) ∧
    Nonempty (Witness a s Ω n (Cargo I) (embed a s Ω n I u x)
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x) [])
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x)
        (word a Ω n (metricFirst a s Ω n I x target mode k)))) := by
  have qualified := actual_both_same_original_mixed_histories_are_qualified
    a s Ω n I x target mode k positive outside
  exact ⟨⟨receiveComputedHistory a s Ω n I u _ qualified.1⟩,
    ⟨receiveComputedHistory a s Ω n I u _ qualified.2⟩⟩

theorem actual_order_deformation_constructs_original_role_paths
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : sourceGate a s Ω n I x)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    SSMOriginalReceivingR3HistoryBoundary.Path a s Ω n (Cargo I) (embed a s Ω n I u x)
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x) [])
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x)
        (word a Ω n (orderFirst a s Ω n I x target mode k))) ∧
    SSMOriginalReceivingR3HistoryBoundary.Path a s Ω n (Cargo I) (embed a s Ω n I u x)
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x) [])
      (ofProgram a s Ω n (Cargo I) (embed a s Ω n I u x)
        (word a Ω n (metricFirst a s Ω n I x target mode k))) := by
  have qualified := actual_both_same_original_mixed_histories_are_qualified
    a s Ω n I x target mode k positive outside
  let left := receiveComputedHistory a s Ω n I u _ qualified.1
  let right := receiveComputedHistory a s Ω n I u _ qualified.2
  exact ⟨actual_successful_word_has_role_path a s Ω n (Cargo I) (embed a s Ω n I u x) _ _ left.admitted,
    actual_successful_word_has_role_path a s Ω n (Cargo I) (embed a s Ω n I u x) _ _ right.admitted⟩

theorem actual_all_complete_original_future_current_readers_match
    (law : LocalLaw.LocalLawParameters) (u : FockHilbert a)
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : NativeUseGate a x.native)
    (outside : endpoint a x.native ∉ kernelStage a mode k) (q : SourceContext Ω n I) :
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
      (word a Ω n (orderFirst a s Ω n I x target mode k)) (embed a s Ω n I u x)).map
        (fun y => completeObserve a s Ω n I law (project a s Ω n I y) q) =
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n (Cargo I)
      (word a Ω n (metricFirst a s Ω n I x target mode k)) (embed a s Ω n I u x)).map
        (fun y => completeObserve a s Ω n I law (project a s Ω n I y) q) := by
  rw [actual_original_complete_context_square,actual_original_complete_context_square]
  exact actual_all_complete_future_current_readers_match a s Ω n I law x target mode k positive outside q

theorem actual_outer_original_failed_order_occurrences_are_not_reset
    (u : FockHilbert a) (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : NativeUseGate a x.native)
    (atKernel : endpoint a x.native ∈ kernelStage a mode k) :
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n (Cargo I)
      (word a Ω n (orderFirst a s Ω n I x target mode k)) (embed a s Ω n I u x) = some 0 ∧
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n (Cargo I)
      (word a Ω n (metricFirst a s Ω n I x target mode k)) (embed a s Ω n I u x) = some 1 := by
  rw [actual_all_original_first_failures_exact,actual_all_original_first_failures_exact]
  exact actual_failed_order_keeps_different_outer_occurrence_indices
    a s Ω n I x target mode k positive atKernel

end AASCKleinGordon.StructuralSM.SourceOrderOriginal
