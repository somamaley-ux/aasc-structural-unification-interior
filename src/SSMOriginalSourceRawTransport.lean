import SSMOriginalSourceRawAdmission

/-!
Actual invertible scalar-coordinate transports of the native word source.
The original source memory moves covariantly; it is not asserted identical as
a different original performance. All primitive words, native consequences,
first failures, guards and quotient continuations commute. No physical metric
or Lorentz interpretation supplies these algebraic proofs.
-/

noncomputable section
set_option maxHeartbeats 800000

namespace SSMOriginalSourceRawTransport

open AASCKleinGordon SSMOriginalSourceRawPreparation
open SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission

theorem run_smul (a : Parameters) (word : List Operation) (coefficient : ℂ)
    (state : FiniteParticleCore) :
    run a word (coefficient • state) = coefficient • run a word state := by
  induction word generalizing state with
  | nil => rfl
  | cons operation rest ih =>
    change run a rest (step a operation (coefficient • state)) =
      coefficient • run a rest (step a operation state)
    rw [map_smul, ih]

theorem first_zero_smul (a : Parameters) (word : List Operation) (coefficient : ℂ)
    (hc : coefficient ≠ 0) (state : FiniteParticleCore) :
    firstZero a word (coefficient • state) = firstZero a word state := by
  classical
  induction word generalizing state with
  | nil => rfl
  | cons operation rest ih =>
    simp only [firstZero, map_smul, smul_eq_zero, hc, false_or]
    split_ifs with hz
    · rfl
    · rw [ih]

def transportHistory (coefficient : ℂˣ) (history : History) : History :=
  ⟨(coefficient : ℂ) • history.original, history.program⟩

theorem original_memory_transport_square (coefficient : ℂˣ) (history : History) :
    (transportHistory coefficient history).original =
      (coefficient : ℂ) • history.original := rfl

theorem original_program_transport_square (coefficient : ℂˣ) (history : History) :
    (transportHistory coefficient history).program = history.program := rfl

theorem transport_history_one (history : History) :
    transportHistory 1 history = history := by
  cases history
  simp [transportHistory]

theorem transport_history_mul (left right : ℂˣ) (history : History) :
    transportHistory (left * right) history =
      transportHistory left (transportHistory right history) := by
  cases history
  simp [transportHistory, mul_smul]

def transportHistoryEquiv (coefficient : ℂˣ) : History ≃ History where
  toFun := transportHistory coefficient
  invFun := transportHistory coefficient⁻¹
  left_inv history := by
    rw [← transport_history_mul, inv_mul_cancel, transport_history_one]
  right_inv history := by
    rw [← transport_history_mul, mul_inv_cancel, transport_history_one]

theorem endpoint_transport (a : Parameters) (coefficient : ℂˣ) (history : History) :
    endpoint a (transportHistory coefficient history) =
      (coefficient : ℂ) • endpoint a history :=
  run_smul a history.program coefficient history.original

theorem failure_transport (a : Parameters) (coefficient : ℂˣ) (history : History) :
    failureReadout a (transportHistory coefficient history) = failureReadout a history :=
  first_zero_smul a history.program coefficient coefficient.ne_zero history.original

theorem all_word_test_transport (a : Parameters) (coefficient : ℂˣ) (history : History)
    (word : List Operation) :
    Success a (endpoint a (transportHistory coefficient history)) word ↔
      Success a (endpoint a history) word := by
  rw [endpoint_transport]
  simp [Success, run_smul, smul_eq_zero, coefficient.ne_zero]

theorem append_transport (coefficient : ℂˣ) (history : History) (extra : List Operation) :
    transportHistory coefficient (append history extra) =
      append (transportHistory coefficient history) extra := rfl

theorem profile_transport (a : Parameters) (coefficient : ℂˣ) (left right : History)
    (same : SameProfile a left right) :
    SameProfile a (transportHistory coefficient left) (transportHistory coefficient right) := by
  refine ⟨congrArg (fun x => (coefficient : ℂ) • x) same.1, same.2.1, ?_, ?_⟩
  · rw [failure_transport, failure_transport]
    exact same.2.2.1
  · intro word
    rw [all_word_test_transport, all_word_test_transport]
    exact same.2.2.2 word

def transportClass (a : Parameters) (coefficient : ℂˣ) : ProfileClass a → ProfileClass a :=
  Quotient.map (transportHistory coefficient)
    (fun left right same => profile_transport a coefficient left right same)

theorem transport_class_one (a : Parameters) (history : ProfileClass a) :
    transportClass a 1 history = history := by
  induction history using Quotient.inductionOn with
  | h history =>
    change Quotient.mk _ (transportHistory 1 history) = Quotient.mk _ history
    rw [transport_history_one]

theorem transport_class_mul (a : Parameters) (left right : ℂˣ) (history : ProfileClass a) :
    transportClass a (left * right) history =
      transportClass a left (transportClass a right history) := by
  induction history using Quotient.inductionOn with
  | h history =>
    change Quotient.mk _ (transportHistory (left * right) history) =
      Quotient.mk _ (transportHistory left (transportHistory right history))
    rw [transport_history_mul]

def transportClassEquiv (a : Parameters) (coefficient : ℂˣ) : ProfileClass a ≃ ProfileClass a where
  toFun := transportClass a coefficient
  invFun := transportClass a coefficient⁻¹
  left_inv history := by
    rw [← transport_class_mul, inv_mul_cancel, transport_class_one]
  right_inv history := by
    rw [← transport_class_mul, mul_inv_cancel, transport_class_one]

theorem quotient_continuation_transport (a : Parameters) (coefficient : ℂˣ)
    (history : ProfileClass a) (extra : List Operation) :
    transportClass a coefficient (continueClass a extra history) =
      continueClass a extra (transportClass a coefficient history) := by
  induction history using Quotient.inductionOn with
  | h history => rfl

theorem native_gate_transport (a : Parameters) (coefficient : ℂˣ) (history : History) :
    NativeUseGate a (transportHistory coefficient history) ↔ NativeUseGate a history := by
  unfold NativeUseGate
  rw [failure_transport]
  change ((coefficient : ℂ) • history.original ≠ 0 ∧ _) ↔ _
  simp [smul_eq_zero, coefficient.ne_zero]

theorem native_guard_transport (a : Parameters) (coefficient : ℂˣ)
    (history : History) (extra : List Operation) :
    NativeGuard a (transportHistory coefficient history) extra ↔ NativeGuard a history extra := by
  unfold NativeGuard
  rw [endpoint_transport, first_zero_smul a extra coefficient coefficient.ne_zero]

theorem quotient_gate_transport (a : Parameters) (coefficient : ℂˣ) (history : ProfileClass a) :
    nativeGateClass a (transportClass a coefficient history) ↔ nativeGateClass a history := by
  induction history using Quotient.inductionOn with
  | h history => exact native_gate_transport a coefficient history

theorem quotient_guard_transport (a : Parameters) (coefficient : ℂˣ)
    (history : ProfileClass a) (extra : List Operation) :
    nativeGuardClass a extra (transportClass a coefficient history) ↔
      nativeGuardClass a extra history := by
  induction history using Quotient.inductionOn with
  | h history => exact native_guard_transport a coefficient history extra

end SSMOriginalSourceRawTransport
