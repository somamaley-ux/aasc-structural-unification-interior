import SSMNativeOrderOriginalUseReception
import SSMRetainedMixedHistories
import SSMRetainedSourceObservations

/-! A SAME-source, calculated-domain order/metric-deformation square. The metric
target is an existing admitted original EH operand; no desired deformation or
bridge certificate is input. The native order guard comes from the actual
annihilation filtration. Final current-source equality gives ALL complete
future current readers. Differently ordered history words and failed-prefix
indices remain separate. This lower square is not a declaration that the whole
inherited SR7 Word/Wdef or MGN bridge has already been identified. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.SourceOrderMetric
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.NativeOrderDeformation
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
open scoped SchwartzMap
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

abbrev AdmittedMetricTarget := {H : MetricSourceProbe Ω // H ∈ wickOriginalMetricNeighborhood Ω}

def retarget (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω) :
    RawDiagramSource a s Ω n I :=
  {x with old := {x.old with data := {x.old.data with metric := target}}}

def metricJump (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω) :
    MetricSourceProbe Ω := target.val - x.old.data.metric.val

def afterOrder (x : RawDiagramSource a s Ω n I) (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    RawDiagramSource a s Ω n I := {x with native := append x.native (annihilationWord mode k)}

theorem actual_target_jump_reaches_admitted_operand (x : RawDiagramSource a s Ω n I)
    (target : AdmittedMetricTarget Ω) :
    x.old.data.metric.val + metricJump a s Ω n I x target = target.val := by
  unfold metricJump
  abel

theorem actual_metric_target_step (x : RawDiagramSource a s Ω n I)
    (target : AdmittedMetricTarget Ω) :
    execute a s Ω n I (.varyMetric (metricJump a s Ω n I x target)) x =
      some (retarget a s Ω n I x target) := by
  simp only [execute,actual_target_jump_reaches_admitted_operand,dif_pos target.property]; rfl

theorem actual_order_step (x : RawDiagramSource a s Ω n I)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : NativeUseGate a x.native)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    execute a s Ω n I (.native (annihilationWord mode k)) x =
      some (afterOrder a s Ω n I x mode k) := by
  have guard := (actual_native_order_guard_square a mode k x.native positive).mpr outside
  simp only [execute,if_pos (And.intro positive guard)]; rfl

theorem actual_order_domain_computed_from_original_kernel (x : RawDiagramSource a s Ω n I)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : NativeUseGate a x.native) :
    (execute a s Ω n I (.native (annihilationWord mode k)) x).isSome = true ↔
      endpoint a x.native ∉ kernelStage a mode k := by
  rw [native_operation_domain,actual_native_order_guard_square a mode k x.native positive]
  simp only [positive,true_and]

theorem actual_partial_order_metric_square (x : RawDiagramSource a s Ω n I)
    (target : AdmittedMetricTarget Ω) (mode : 𝓢(Momentum,ℂ)) (k : ℕ)
    (positive : NativeUseGate a x.native)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    runWord a s Ω n I
      [.native (annihilationWord mode k),.varyMetric (metricJump a s Ω n I x target)] x =
        some (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) ∧
    runWord a s Ω n I
      [.varyMetric (metricJump a s Ω n I x target),.native (annihilationWord mode k)] x =
        some (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) := by
  have native := actual_order_step a s Ω n I x mode k positive outside
  have metric := actual_metric_target_step a s Ω n I x target
  have nativeAfter := actual_order_step a s Ω n I (retarget a s Ω n I x target)
    mode k positive outside
  have metricAfter := actual_metric_target_step a s Ω n I (afterOrder a s Ω n I x mode k) target
  constructor
  · change (execute a s Ω n I (.native (annihilationWord mode k)) x).bind
      (fun y => (execute a s Ω n I (.varyMetric (metricJump a s Ω n I x target)) y).bind
        (fun z => some z)) = _
    rw [native]
    change (execute a s Ω n I (.varyMetric (metricJump a s Ω n I x target))
      (afterOrder a s Ω n I x mode k)).bind (fun z => some z) = _
    have step : execute a s Ω n I (.varyMetric (metricJump a s Ω n I x target))
        (afterOrder a s Ω n I x mode k) =
        some (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) := metricAfter
    rw [step]
    rfl
  · change (execute a s Ω n I (.varyMetric (metricJump a s Ω n I x target)) x).bind
      (fun y => (execute a s Ω n I (.native (annihilationWord mode k)) y).bind
        (fun z => some z)) = _
    rw [metric]
    change (execute a s Ω n I (.native (annihilationWord mode k))
      (retarget a s Ω n I x target)).bind (fun z => some z) = _
    have step : execute a s Ω n I (.native (annihilationWord mode k))
        (retarget a s Ω n I x target) =
        some (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) := nativeAfter
    rw [step]
    rfl

theorem actual_all_complete_future_current_readers_match
    (law : LocalLaw.LocalLawParameters) (x : RawDiagramSource a s Ω n I)
    (target : AdmittedMetricTarget Ω) (mode : 𝓢(Momentum,ℂ)) (k : ℕ)
    (positive : NativeUseGate a x.native)
    (outside : endpoint a x.native ∉ kernelStage a mode k) (q : SourceContext Ω n I) :
    (runWord a s Ω n I
      [.native (annihilationWord mode k),.varyMetric (metricJump a s Ω n I x target)] x).map
        (fun y => completeObserve a s Ω n I law y q) =
    (runWord a s Ω n I
      [.varyMetric (metricJump a s Ω n I x target),.native (annihilationWord mode k)] x).map
        (fun y => completeObserve a s Ω n I law y q) := by
  have square := actual_partial_order_metric_square a s Ω n I x target mode k positive outside
  rw [square.1,square.2]

theorem actual_failed_order_keeps_different_outer_occurrence_indices
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : NativeUseGate a x.native)
    (atKernel : endpoint a x.native ∈ kernelStage a mode k) :
    sourceFirstFailure a s Ω n I
      [.native (annihilationWord mode k),.varyMetric (metricJump a s Ω n I x target)] x = some 0 ∧
    sourceFirstFailure a s Ω n I
      [.varyMetric (metricJump a s Ω n I x target),.native (annihilationWord mode k)] x = some 1 := by
  have guardFails : ¬ NativeGuard a x.native (annihilationWord mode k) := by
    intro guard
    exact ((actual_native_order_guard_square a mode k x.native positive).mp guard) atKernel
  have failed : execute a s Ω n I (.native (annihilationWord mode k)) x = none := by
    simp [execute,guardFails]
  have failedAfter : execute a s Ω n I (.native (annihilationWord mode k))
      (retarget a s Ω n I x target) = none := by
    simp [execute,retarget,guardFails]
  have metric := actual_metric_target_step a s Ω n I x target
  simp only [sourceFirstFailure,failed,metric,failedAfter,Option.map_some]; trivial

theorem actual_both_branches_preserve_calculated_source_gate
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (positive : sourceGate a s Ω n I x)
    (outside : endpoint a x.native ∉ kernelStage a mode k) :
    sourceGate a s Ω n I (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target) :=
  run_word_preserves_source_gate a s Ω n I _ _ _ positive
    (actual_partial_order_metric_square a s Ω n I x target mode k positive.1 outside).1

theorem actual_two_source_histories_keep_original_and_distinct_order
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    (⟨x,[.native (annihilationWord mode k),.varyMetric (metricJump a s Ω n I x target)]⟩ :
      MixedHistory a s Ω n I).original = x ∧
    (⟨x,[.varyMetric (metricJump a s Ω n I x target),.native (annihilationWord mode k)]⟩ :
      MixedHistory a s Ω n I).original = x ∧
    ([.native (annihilationWord mode k),.varyMetric (metricJump a s Ω n I x target)] :
      List (SourceOperation Ω n)) ≠
      [.varyMetric (metricJump a s Ω n I x target),.native (annihilationWord mode k)] := by
  refine ⟨rfl,rfl,?_⟩
  intro same
  cases same

theorem actual_final_native_and_law_operands_are_retained
    (x : RawDiagramSource a s Ω n I) (target : AdmittedMetricTarget Ω)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target).native.original = x.native.original ∧
    (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target).coefficients = x.coefficients ∧
    (retarget a s Ω n I (afterOrder a s Ω n I x mode k) target).old.data.metric = target :=
  ⟨rfl,rfl,rfl⟩

end AASCKleinGordon.StructuralSM.SourceOrderMetric
