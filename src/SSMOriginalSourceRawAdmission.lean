import SSMOriginalSourceRawProfile

/-!
An explicit native primitive-use gate and continuation guard on the SAME full
raw grammar. These are calculated from actual execution/failure, not received
certificates for the original physical source. The exact gate/append square,
quotient descent and actual correction guards are proof conclusions.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped SchwartzMap

namespace SSMOriginalSourceRawAdmission

open AASCKleinGordon SSMOriginalSourceRawPreparation
open SSMOriginalSourceOneModeRepair SSMOriginalSourceRawProfile
attribute [local instance] Classical.propDecidable

def NativeUseGate (a : Parameters) (history : History) : Prop :=
  history.original ≠ 0 ∧ failureReadout a history = none

def NativeGuard (a : Parameters) (history : History) (extra : List Operation) : Prop :=
  firstZero a extra (endpoint a history) = none

theorem native_gate_actual_endpoint (a : Parameters) (history : History) :
    NativeUseGate a history ↔ history.original ≠ 0 ∧ endpoint a history ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.1, (no_failure_iff_terminal_nonzero a _ _ h.1).mp h.2⟩
  · intro h
    exact ⟨h.1, (no_failure_iff_terminal_nonzero a _ _ h.1).mpr h.2⟩

theorem native_gate_append_square (a : Parameters) (history : History)
    (extra : List Operation) :
    NativeUseGate a (append history extra) ↔
      NativeUseGate a history ∧ NativeGuard a history extra := by
  unfold NativeUseGate NativeGuard failureReadout endpoint append
  rw [first_zero_append]
  cases firstZero a history.program history.original <;> simp

theorem native_guard_actual_endpoint (a : Parameters) (history : History)
    (positive : NativeUseGate a history) (extra : List Operation) :
    NativeGuard a history extra ↔ endpoint a (append history extra) ≠ 0 := by
  have he := (native_gate_actual_endpoint a history).mp positive
  simpa only [NativeGuard, endpoint, append, run_append] using
    no_failure_iff_terminal_nonzero a extra (endpoint a history) he.2

theorem native_profile_gate_invariant (a : Parameters) (left right : History)
    (same : SameProfile a left right) : NativeUseGate a left ↔ NativeUseGate a right := by
  unfold NativeUseGate
  rw [same.1, same.2.2.1]

theorem native_profile_guard_invariant (a : Parameters) (left right : History)
    (same : SameProfile a left right) (extra : List Operation) :
    NativeGuard a left extra ↔ NativeGuard a right extra := by
  unfold NativeGuard
  rw [all_word_tests_determine_first_zero a _ _ same.2.2.2 extra]

def nativeGateClass (a : Parameters) : ProfileClass a → Prop :=
  Quotient.lift (NativeUseGate a)
    (fun left right same => propext (native_profile_gate_invariant a left right same))

def nativeGuardClass (a : Parameters) (extra : List Operation) : ProfileClass a → Prop :=
  Quotient.lift (fun history => NativeGuard a history extra)
    (fun left right same => propext (native_profile_guard_invariant a left right same extra))

theorem native_quotient_gate_square (a : Parameters) (history : History) :
    nativeGateClass a (Quotient.mk _ history) ↔ NativeUseGate a history := Iff.rfl

theorem native_quotient_guard_square (a : Parameters) (history : History)
    (extra : List Operation) :
    nativeGuardClass a extra (Quotient.mk _ history) ↔ NativeGuard a history extra := Iff.rfl

theorem native_quotient_continuation_square (a : Parameters) (history : ProfileClass a)
    (extra : List Operation) :
    nativeGateClass a (continueClass a extra history) ↔
      nativeGateClass a history ∧ nativeGuardClass a extra history := by
  induction history using Quotient.inductionOn with
  | h history => exact native_gate_append_square a history extra

theorem actual_failed_gate_never_restored (a : Parameters) (history : History)
    (index : Nat) (failed : failureReadout a history = some index)
    (extra : List Operation) : ¬NativeUseGate a (append history extra) := by
  intro h
  have retained := append_retains_failed_occurrence a history extra index failed
  rw [h.2] at retained
  simp at retained

def initialHistory (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : History :=
  ⟨source a mode, []⟩

def perturbedHistory (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : History :=
  append (initialHistory a mode) (perturbation mode)

theorem actual_initial_native_gate (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) : NativeUseGate a (initialHistory a mode) :=
  ⟨source_nonzero a mode hm, rfl⟩

theorem actual_perturbation_native_guard (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) : NativeGuard a (initialHistory a mode) (perturbation mode) := by
  apply (native_guard_actual_endpoint a _ (actual_initial_native_gate a mode hm) _).mpr
  change run a (perturbation mode) (source a mode) ≠ 0
  rw [perturbation_actual_endpoint a mode hm]
  exact vacuum_nonzero mode hm

theorem actual_perturbed_native_gate (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) : NativeUseGate a (perturbedHistory a mode) :=
  (native_gate_append_square a _ _).mpr
    ⟨actual_initial_native_gate a mode hm, actual_perturbation_native_guard a mode hm⟩

theorem actual_correction_native_guard (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) : NativeGuard a (perturbedHistory a mode) (correction a mode) := by
  apply (native_guard_actual_endpoint a _ (actual_perturbed_native_gate a mode hm) _).mpr
  change run a (perturbation mode ++ correction a mode) (source a mode) ≠ 0
  rw [corrected_actual_endpoint a mode hm]
  exact source_nonzero a mode hm

theorem actual_restored_native_gate (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    NativeUseGate a (append (perturbedHistory a mode) (correction a mode)) :=
  (native_gate_append_square a _ _).mpr
    ⟨actual_perturbed_native_gate a mode hm, actual_correction_native_guard a mode hm⟩

theorem actual_future_annihilation_guard_fails (a : Parameters)
    (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    ¬NativeGuard a (perturbedHistory a mode) (perturbation mode) := by
  rw [native_guard_actual_endpoint a _ (actual_perturbed_native_gate a mode hm)]
  change ¬run a (perturbation mode ++ perturbation mode) (source a mode) ≠ 0
  rw [actual_failed_endpoint a mode hm]
  simp

end SSMOriginalSourceRawAdmission
