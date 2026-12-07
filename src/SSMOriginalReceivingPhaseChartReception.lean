import SSMOriginalReceivingPhaseHistories
import SSMOriginalReceivingResponseChartTransport

/-! Reversible coordinate reception of the ENTIRE existing 069 grammar.
Original Base/cargo and exact failure indices are retained. Probe forms and
linear/translation operations move by the actual constructed chart map.
Phase labels stay fixed: their exact Weyl readback is constant on nonzero
responses, while the zero domain is reflected by invertibility. This is a
proved source-relative skin action, not every physical A1 gauge arrow. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingPhaseChartReception
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource)
open SSMOriginalReceivingNativeWeylComparison (Label edgePhase)
open SSMOriginalReceivingWeylPartialPhaseUse
open SSMOriginalReceivingResponseChartTransport (changeSource changeOperation)
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def operation (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a) : Operation a Ω n → Operation a Ω n
  | .original op => .original (changeOperation Ω n (FockHilbert a) E op)
  | .phase g h => .phase g h

theorem actual_phase_readback_domain_and_value_square
    (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (x : RawSource a s Ω n (FockHilbert a) M) (g h : Label) :
    phaseUse a s Ω n M g h (changeSource a s Ω n (FockHilbert a) M E x) =
      phaseUse a s Ω n M g h x := by
  by_cases zero : x.response = 0
  · simp [changeSource,phaseUse,zero]
  · have nonzero : (changeSource a s Ω n (FockHilbert a) M E x).response ≠ 0 := by
      change E x.response ≠ 0
      intro vanished
      apply zero
      exact E.injective (by simpa only [map_zero] using vanished)
    rw [(actual_phase_use_is_fixed_paths_readback a s Ω n M g h _).mpr nonzero,
      (actual_phase_use_is_fixed_paths_readback a s Ω n M g h x).mpr zero]

theorem actual_primitive_square (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (op : Operation a Ω n) (x : RawSource a s Ω n (FockHilbert a) M) :
    execute a s Ω n M (operation a Ω n E op) (changeSource a s Ω n (FockHilbert a) M E x) =
      (execute a s Ω n M op x).map (changeSource a s Ω n (FockHilbert a) M E) := by
  cases op with
  | original original =>
      exact SSMOriginalReceivingResponseChartTransport.actual_entire_primitive_execution_square
        a s Ω n (FockHilbert a) M E original x
  | phase g h =>
      simp only [operation,execute,actual_phase_readback_domain_and_value_square]
      cases phaseUse a s Ω n M g h x <;> rfl

theorem actual_all_enriched_words_square (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (word : List (Operation a Ω n)) (x : RawSource a s Ω n (FockHilbert a) M) :
    run a s Ω n M (word.map (operation a Ω n E)) (changeSource a s Ω n (FockHilbert a) M E x) =
      (run a s Ω n M word x).map (changeSource a s Ω n (FockHilbert a) M E) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons,run,actual_primitive_square]
      cases result : execute a s Ω n M op x with
      | none => rfl
      | some y => exact ih y

theorem actual_all_enriched_first_failures_exact (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (word : List (Operation a Ω n)) (x : RawSource a s Ω n (FockHilbert a) M) :
    firstFailure a s Ω n M (word.map (operation a Ω n E))
      (changeSource a s Ω n (FockHilbert a) M E x) = firstFailure a s Ω n M word x := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons,firstFailure,actual_primitive_square]
      cases result : execute a s Ω n M op x with
      | none => rfl
      | some y => exact congrArg (Option.map Nat.succ) (ih y)

def history (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (h : SSMOriginalReceivingPhaseHistories.History a s Ω n M) :
    SSMOriginalReceivingPhaseHistories.History a s Ω n M :=
  ⟨changeSource a s Ω n (FockHilbert a) M E h.original,h.program.map (operation a Ω n E)⟩

theorem actual_original_history_status_square (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (h : SSMOriginalReceivingPhaseHistories.History a s Ω n M) :
    SSMOriginalReceivingPhaseHistories.historyGate a s Ω n M (history a s Ω n M E h) ↔
      SSMOriginalReceivingPhaseHistories.historyGate a s Ω n M h := by
  simp only [SSMOriginalReceivingPhaseHistories.historyGate,history,
    SSMOriginalReceivingResponseChartTransport.actual_chart_preserves_gate,
    actual_all_enriched_first_failures_exact]

theorem actual_reversible_source_identity_and_composition
    (E F : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (x : RawSource a s Ω n (FockHilbert a) M) :
    changeSource a s Ω n (FockHilbert a) M E.symm
      (changeSource a s Ω n (FockHilbert a) M E x) = x ∧
    changeSource a s Ω n (FockHilbert a) M F
      (changeSource a s Ω n (FockHilbert a) M E x) =
      changeSource a s Ω n (FockHilbert a) M (E.trans F) x :=
  ⟨SSMOriginalReceivingResponseChartTransport.actual_chart_source_inverse a s Ω n _ M E x,rfl⟩

end SSMOriginalReceivingPhaseChartReception
