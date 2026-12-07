import SSMRetainedPreparedSource
import SSMRetainedSourceObservations

/-! Actual perturbation and correction inside the retained WHOLE source.
The old apparatus, actual metric and charged coefficients are unchanged by
these native requests. The actual prepared state and every future native test
are restored; the original memory and changed lineage length are retained.
Thus restoration is not a reset or a claim of equality of complete histories.
The failed mixed request keeps its original index under every later request.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SSMOriginalReceivingWholeRestoration
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile
open SSMOriginalSourceRawAdmission SSMOriginalSourceOneModeRepair
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

abbrev mode := SSMOriginalSourceConcretePreparedWitness.mode

def nativeUpdate (x : RawDiagramSource a s Ω n I) (word : List Operation) :
    RawDiagramSource a s Ω n I := {x with native := append x.native word}

theorem actual_native_update (x : RawDiagramSource a s Ω n I) (word : List Operation)
    (admitted : NativeUseGate a x.native ∧ NativeGuard a x.native word) :
    execute a s Ω n I (.native word) x = some (nativeUpdate a s Ω n I x word) := by
  simp only [execute, if_pos admitted]
  rfl

def disturbedSource (Y : ChargedSM.YukawaParameters I) : RawDiagramSource a s Ω n I :=
  nativeUpdate a s Ω n I (preparedRawSource a s Ω n I Y) (perturbation mode)

def restoredSource (Y : ChargedSM.YukawaParameters I) : RawDiagramSource a s Ω n I :=
  nativeUpdate a s Ω n I (disturbedSource a s Ω n I Y) (correction a mode)

theorem actual_perturbation_step (Y : ChargedSM.YukawaParameters I) :
    execute a s Ω n I (.native (perturbation mode)) (preparedRawSource a s Ω n I Y) =
      some (disturbedSource a s Ω n I Y) := by
  apply actual_native_update
  exact ⟨actual_initial_native_gate a mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero,
    actual_perturbation_native_guard a mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero⟩

theorem actual_correction_step (Y : ChargedSM.YukawaParameters I) :
    execute a s Ω n I (.native (correction a mode)) (disturbedSource a s Ω n I Y) =
      some (restoredSource a s Ω n I Y) := by
  apply actual_native_update
  exact ⟨actual_perturbed_native_gate a mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero,
    actual_correction_native_guard a mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero⟩

theorem actual_repeat_perturbation_fails (Y : ChargedSM.YukawaParameters I) :
    execute a s Ω n I (.native (perturbation mode)) (disturbedSource a s Ω n I Y) = none := by
  have fails := actual_future_annihilation_guard_fails a mode
    SSMOriginalSourceConcretePreparedWitness.mode_nonzero
  change ¬NativeGuard a (disturbedSource a s Ω n I Y).native (perturbation mode) at fails
  simp [execute, fails]

def disturbanceWord : List (SourceOperation Ω n) := [.native (perturbation mode)]
def correctionWord : List (SourceOperation Ω n) := [.native (correction a mode)]

def disturbedHistory (Y : ChargedSM.YukawaParameters I) : MixedHistory a s Ω n I :=
  appendHistory a s Ω n I (preparedMixedHistory a s Ω n I Y) (disturbanceWord Ω n)

def restoredHistory (Y : ChargedSM.YukawaParameters I) : MixedHistory a s Ω n I :=
  appendHistory a s Ω n I (disturbedHistory a s Ω n I Y) (correctionWord a Ω n)

def failedHistory (Y : ChargedSM.YukawaParameters I) : MixedHistory a s Ω n I :=
  appendHistory a s Ω n I (disturbedHistory a s Ω n I Y) (disturbanceWord Ω n)

theorem disturbed_actual_endpoint (Y : ChargedSM.YukawaParameters I) :
    runWord a s Ω n I (disturbedHistory a s Ω n I Y).program
      (disturbedHistory a s Ω n I Y).original = some (disturbedSource a s Ω n I Y) := by
  simp [disturbedHistory, appendHistory, preparedMixedHistory, disturbanceWord,
    runWord, actual_perturbation_step]

theorem restored_actual_endpoint (Y : ChargedSM.YukawaParameters I) :
    runWord a s Ω n I (restoredHistory a s Ω n I Y).program
      (restoredHistory a s Ω n I Y).original = some (restoredSource a s Ω n I Y) := by
  simp [restoredHistory, disturbedHistory, appendHistory, preparedMixedHistory,
    disturbanceWord, correctionWord, runWord, actual_perturbation_step, actual_correction_step]

theorem disturbed_history_gate (Y : ChargedSM.YukawaParameters I) :
    historyGate a s Ω n I (disturbedHistory a s Ω n I Y) :=
  ⟨prepared_raw_source_gate a s Ω n I Y,
    (no_failure_iff_run_some a s Ω n I _ _).mpr ⟨_, disturbed_actual_endpoint a s Ω n I Y⟩⟩

theorem restored_history_gate (Y : ChargedSM.YukawaParameters I) :
    historyGate a s Ω n I (restoredHistory a s Ω n I Y) :=
  ⟨prepared_raw_source_gate a s Ω n I Y,
    (no_failure_iff_run_some a s Ω n I _ _).mpr ⟨_, restored_actual_endpoint a s Ω n I Y⟩⟩

theorem failed_history_actual_first_failure (Y : ChargedSM.YukawaParameters I) :
    historyFirstFailure a s Ω n I (failedHistory a s Ω n I Y) = some 1 := by
  simp [historyFirstFailure, failedHistory, disturbedHistory, appendHistory,
    preparedMixedHistory, disturbanceWord, sourceFirstFailure,
    actual_perturbation_step, actual_repeat_perturbation_fails]

theorem failed_whole_occurrence_never_repaired (Y : ChargedSM.YukawaParameters I)
    (extra : List (SourceOperation Ω n)) :
    historyFirstFailure a s Ω n I (appendHistory a s Ω n I (failedHistory a s Ω n I Y) extra) =
        some 1 ∧
      ¬historyGate a s Ω n I (appendHistory a s Ω n I (failedHistory a s Ω n I Y) extra) :=
  mixed_original_failure_never_repaired a s Ω n I _ 1
    (failed_history_actual_first_failure a s Ω n I Y) extra

theorem joint_old_metric_and_law_retained (Y : ChargedSM.YukawaParameters I) :
    (disturbedSource a s Ω n I Y).old = (preparedRawSource a s Ω n I Y).old ∧
    (restoredSource a s Ω n I Y).old = (preparedRawSource a s Ω n I Y).old ∧
    currentMetric a s Ω n I (restoredSource a s Ω n I Y) =
      currentMetric a s Ω n I (preparedRawSource a s Ω n I Y) ∧
    chargedLaw a s Ω n I (restoredSource a s Ω n I Y) =
      chargedLaw a s Ω n I (preparedRawSource a s Ω n I Y) := ⟨rfl, rfl, rfl, rfl⟩

theorem restored_actual_native_state (Y : ChargedSM.YukawaParameters I) :
    endpoint a (restoredSource a s Ω n I Y).native =
      endpoint a (preparedRawSource a s Ω n I Y).native := by
  exact corrected_actual_endpoint a mode SSMOriginalSourceConcretePreparedWitness.mode_nonzero

theorem restored_all_future_native_tests (Y : ChargedSM.YukawaParameters I) (word : List Operation) :
    Success a (endpoint a (restoredSource a s Ω n I Y).native) word ↔
      Success a (endpoint a (preparedRawSource a s Ω n I Y).native) word := by
  rw [restored_actual_native_state]

theorem original_memory_and_changed_lineage_retained (Y : ChargedSM.YukawaParameters I) :
    (restoredSource a s Ω n I Y).native.original = (preparedRawSource a s Ω n I Y).native.original ∧
    (preparedRawSource a s Ω n I Y).native.program.length = 0 ∧
    (restoredSource a s Ω n I Y).native.program.length = 3 := ⟨rfl, rfl, rfl⟩

end SSMOriginalReceivingWholeRestoration
