import SSMOriginalSourceRawTransport

/-!
A concrete inhabited native word-source instance, not a free successful-source
parameter. Positive analytic parameters and a nonzero Schwartz bump are supplied
as transparent raw mathematical operands; the native positive/correction/failure
properties are derived. Parameter values here are not selected physical constants.
This is not a theorem of complete original physical or SM source admission.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped SchwartzMap

namespace SSMOriginalSourceConcretePreparedWitness

open AASCKleinGordon SSMOriginalSourceRawPreparation
open SSMOriginalSourceOneModeRepair SSMOriginalSourceRawProfile
open SSMOriginalSourceRawAdmission SSMOriginalSourceRawTransport

def parameters : Parameters :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩

def mode : 𝓢(Momentum, ℂ) := Classical.choose exists_nonzero_mode

theorem mode_nonzero : mode ≠ 0 := Classical.choose_spec exists_nonzero_mode

def prepared : FiniteParticleCore := source parameters mode

theorem prepared_nonzero : prepared ≠ 0 := source_nonzero parameters mode mode_nonzero

theorem concrete_native_positive_branch :
    NativeUseGate parameters (initialHistory parameters mode) ∧
    NativeGuard parameters (initialHistory parameters mode) (perturbation mode) ∧
    NativeUseGate parameters (perturbedHistory parameters mode) ∧
    NativeGuard parameters (perturbedHistory parameters mode) (correction parameters mode) ∧
    NativeUseGate parameters
      (append (perturbedHistory parameters mode) (correction parameters mode)) :=
  ⟨actual_initial_native_gate parameters mode mode_nonzero,
    actual_perturbation_native_guard parameters mode mode_nonzero,
    actual_perturbed_native_gate parameters mode mode_nonzero,
    actual_correction_native_guard parameters mode mode_nonzero,
    actual_restored_native_gate parameters mode mode_nonzero⟩

theorem concrete_actual_capability_loss :
    perturbation mode ∈ lostCapability parameters prepared vacuumCore :=
  actual_prospective_loss parameters mode mode_nonzero

theorem concrete_perturbation_nonidentity : prepared ≠ vacuumCore := by
  intro same
  have hs : Success parameters prepared (perturbation mode) :=
    perturbation_success parameters mode mode_nonzero
  have hn : ¬Success parameters vacuumCore (perturbation mode) :=
    concrete_actual_capability_loss.2
  rw [same] at hs
  exact hn hs

theorem concrete_all_word_restoration :
    ∀ word, Success parameters
      (run parameters (perturbation mode ++ correction parameters mode) prepared) word ↔
      Success parameters prepared word :=
  corrected_all_word_tests parameters mode mode_nonzero

theorem concrete_actual_failure_irreversible (extra : List Operation) :
    run parameters ((perturbation mode ++ perturbation mode) ++ extra) prepared = 0 ∧
    firstZero parameters ((perturbation mode ++ perturbation mode) ++ extra) prepared = some 1 :=
  failed_occurrence_never_repaired parameters mode mode_nonzero extra

theorem concrete_native_quotient_nonnull :
    (Quotient.mk (profileSetoid parameters) (retainedHistory parameters mode)) ≠
      Quotient.mk (profileSetoid parameters) (failedHistory parameters mode) :=
  actual_reconstruction_quotient_nonnull parameters mode mode_nonzero

theorem concrete_every_failure_receiver_retains_contrast {Output : Type*}
    (reader : History → Output) (failure : Output → Option Nat)
    (square : ∀ history,
      failure (reader history) = failureReadout parameters history) :
    reader (retainedHistory parameters mode) ≠ reader (failedHistory parameters mode) :=
  actual_witness_survives_every_failure_receiver parameters mode mode_nonzero reader failure square

theorem concrete_coordinate_guard (coefficient : ℂˣ) :
    NativeGuard parameters
      (transportHistory coefficient (perturbedHistory parameters mode))
      (correction parameters mode) :=
  (native_guard_transport parameters coefficient _ _).mpr
    (actual_correction_native_guard parameters mode mode_nonzero)

end SSMOriginalSourceConcretePreparedWitness
