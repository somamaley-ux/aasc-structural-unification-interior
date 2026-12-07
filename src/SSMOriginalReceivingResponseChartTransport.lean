import SSMOriginalReceivingRawResponseHistory

/-! Actual conservative coordinate transport of the ENTIRE declared raw
response grammar. Questions move by the dual inverse; primitive linear maps
are conjugated, translations transported, and original old/native/metric
operations remain literal. Execution, domains and first failures are proof
conclusions, not preservation fields. This is an explicit coordinate action,
not an assertion that it exhausts original physical A1 gauge arrows.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingResponseChartTransport
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (V M : Type) [AddCommGroup V] [Module ℂ V]

def changeSource (E : V ≃ₗ[ℂ] V) (x : RawSource a s Ω n V M) : RawSource a s Ω n V M :=
  {x with response := E x.response}

def changeOperation (E : V ≃ₗ[ℂ] V) : ResponseOperation Ω n V → ResponseOperation Ω n V
  | .legacy op => .legacy op
  | .linear L => .linear (E.toLinearMap.comp (L.comp E.symm.toLinearMap))
  | .translate v => .translate (E v)
  | .compare ℓ t => .compare (ℓ.comp E.symm.toLinearMap) t
  | .chargeNative ℓ => .chargeNative (ℓ.comp E.symm.toLinearMap)

theorem actual_chart_source_identity (x : RawSource a s Ω n V M) :
    changeSource a s Ω n V M (LinearEquiv.refl ℂ V) x = x := rfl

theorem actual_chart_source_composition (E F : V ≃ₗ[ℂ] V) (x : RawSource a s Ω n V M) :
    changeSource a s Ω n V M F (changeSource a s Ω n V M E x) =
      changeSource a s Ω n V M (E.trans F) x := rfl

theorem actual_chart_operation_identity (op : ResponseOperation Ω n V) :
    changeOperation Ω n V (LinearEquiv.refl ℂ V) op = op := by
  cases op <;> simp [changeOperation]

theorem actual_chart_operation_composition (E F : V ≃ₗ[ℂ] V)
    (op : ResponseOperation Ω n V) :
    changeOperation Ω n V F (changeOperation Ω n V E op) =
      changeOperation Ω n V (E.trans F) op := by
  cases op with
  | legacy op => rfl
  | linear L =>
      simp only [changeOperation]
      congr 1
  | translate v => rfl
  | compare ℓ t =>
      simp only [changeOperation]
      congr 1
  | chargeNative ℓ =>
      simp only [changeOperation]
      congr 1

theorem actual_chart_source_inverse (E : V ≃ₗ[ℂ] V) (x : RawSource a s Ω n V M) :
    changeSource a s Ω n V M E.symm (changeSource a s Ω n V M E x) = x := by
  simp [changeSource]

theorem actual_chart_preserves_gate (E : V ≃ₗ[ℂ] V) (x : RawSource a s Ω n V M) :
    gate a s Ω n V M (changeSource a s Ω n V M E x) ↔ gate a s Ω n V M x := Iff.rfl

theorem actual_entire_primitive_execution_square (E : V ≃ₗ[ℂ] V)
    (op : ResponseOperation Ω n V) (x : RawSource a s Ω n V M) :
    execute a s Ω n V M (changeOperation Ω n V E op) (changeSource a s Ω n V M E x) =
      (execute a s Ω n V M op x).map (changeSource a s Ω n V M E) := by
  cases op with
  | legacy op => simp [execute,changeOperation,changeSource,Option.map_map,Function.comp_def]
  | linear L => simp [execute,changeOperation,changeSource]
  | translate v => simp [execute,changeOperation,changeSource,map_add]
  | compare ℓ t => simp [execute,changeOperation,changeSource,Option.map_map,Function.comp_def]
  | chargeNative ℓ => simp [execute,changeOperation,changeSource,Option.map_map,Function.comp_def]

theorem actual_entire_word_execution_square (E : V ≃ₗ[ℂ] V)
    (word : List (ResponseOperation Ω n V)) (x : RawSource a s Ω n V M) :
    run a s Ω n V M (word.map (changeOperation Ω n V E)) (changeSource a s Ω n V M E x) =
      (run a s Ω n V M word x).map (changeSource a s Ω n V M E) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons,run,actual_entire_primitive_execution_square]
      cases result : execute a s Ω n V M op x with
      | none => rfl
      | some y => exact ih y

theorem actual_entire_word_first_failure_square (E : V ≃ₗ[ℂ] V)
    (word : List (ResponseOperation Ω n V)) (x : RawSource a s Ω n V M) :
    firstFailure a s Ω n V M (word.map (changeOperation Ω n V E)) (changeSource a s Ω n V M E x) =
      firstFailure a s Ω n V M word x := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons,firstFailure,actual_entire_primitive_execution_square]
      cases result : execute a s Ω n V M op x with
      | none => rfl
      | some y => exact congrArg (Option.map Nat.succ) (ih y)

theorem actual_entire_word_domain_square (E : V ≃ₗ[ℂ] V)
    (word : List (ResponseOperation Ω n V)) (x : RawSource a s Ω n V M) :
    (run a s Ω n V M (word.map (changeOperation Ω n V E))
      (changeSource a s Ω n V M E x)).isSome = (run a s Ω n V M word x).isSome := by
  rw [actual_entire_word_execution_square]
  cases run a s Ω n V M word x <;> rfl

def changeHistory (E : V ≃ₗ[ℂ] V)
    (h : SSMOriginalReceivingRawResponseHistory.History a s Ω n V M) :
    SSMOriginalReceivingRawResponseHistory.History a s Ω n V M :=
  ⟨changeSource a s Ω n V M E h.original,h.program.map (changeOperation Ω n V E)⟩

theorem actual_whole_history_status_square (E : V ≃ₗ[ℂ] V)
    (h : SSMOriginalReceivingRawResponseHistory.History a s Ω n V M) :
    SSMOriginalReceivingRawResponseHistory.historyGate a s Ω n V M
      (changeHistory a s Ω n V M E h) ↔
    SSMOriginalReceivingRawResponseHistory.historyGate a s Ω n V M h := by
  simp only [SSMOriginalReceivingRawResponseHistory.historyGate,changeHistory,
    actual_chart_preserves_gate,actual_entire_word_first_failure_square]

theorem actual_coordinate_source_retains_original_ports (E : V ≃ₗ[ℂ] V)
    (x : RawSource a s Ω n V M) :
    (changeSource a s Ω n V M E x).base = x.base ∧
      (changeSource a s Ω n V M E x).retained = x.retained := ⟨rfl,rfl⟩

end SSMOriginalReceivingResponseChartTransport
