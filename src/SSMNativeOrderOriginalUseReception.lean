import SSMNativeOrderDeformationSection
import SSMOriginalSourceRawAdmission

/-! Full-core order probes are literal existing native programs. Their domains
and failures are computed, with original history retained. This receives lower
operator data into the existing raw-use interface; it does not identify that
interface with the entire inherited physical Wdef/Word ledger. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.NativeOrderDeformation
open AASCKleinGordon SSMOriginalSourceOneModeRepair SSMOriginalSourceRawPreparation
open SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
open scoped SchwartzMap

def annihilationWord (mode : 𝓢(Momentum,ℂ)) (k : ℕ) : List Operation :=
  List.replicate k (.annihilate mode)

theorem actual_repeated_native_run (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (k : ℕ) (state : FiniteParticleCore) :
    run a (annihilationWord mode k) state = annihilationPower a mode k state := by
  induction k generalizing state with
  | zero => rfl
  | succ k ih =>
    change run a (.annihilate mode :: annihilationWord mode k) state =
      annihilationCore a mode (annihilationPower a mode k state)
    change run a (annihilationWord mode k) (annihilationCore a mode state) = _
    rw [ih,actual_annihilation_power_commutes]

theorem actual_native_order_guard_square (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (k : ℕ) (history : History) (positive : NativeUseGate a history) :
    NativeGuard a history (annihilationWord mode k) ↔
      endpoint a history ∉ kernelStage a mode k := by
  rw [native_guard_actual_endpoint a history positive]
  change run a (history.program ++ annihilationWord mode k) history.original ≠ 0 ↔ _
  rw [run_append,actual_repeated_native_run]
  rfl

theorem actual_kernel_detected_by_failed_original_guard (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (history : History)
    (positive : NativeUseGate a history) :
    endpoint a history ∈ kernelStage a mode k ↔
      ¬ NativeGuard a history (annihilationWord mode k) := by
  rw [actual_native_order_guard_square a mode k history positive]
  exact (not_not).symm

theorem actual_native_order_no_failure_square (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (k : ℕ) (state : FiniteParticleCore) (occupied : state ≠ 0) :
    firstZero a (annihilationWord mode k) state = none ↔
      state ∉ kernelStage a mode k := by
  rw [no_failure_iff_terminal_nonzero a _ _ occupied,actual_repeated_native_run]
  rfl

theorem actual_order_probe_preserves_original_record (mode : 𝓢(Momentum,ℂ))
    (k : ℕ) (history : History) :
    (append history (annihilationWord mode k)).original = history.original := rfl

theorem actual_order_failed_occurrence_never_relicensed (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (k index : ℕ) (history : History)
    (failed : failureReadout a (append history (annihilationWord mode k)) = some index)
    (extra : List Operation) :
    failureReadout a (append (append history (annihilationWord mode k)) extra) = some index ∧
    ¬ NativeUseGate a (append (append history (annihilationWord mode k)) extra) :=
  ⟨append_retains_failed_occurrence a _ extra index failed,
    actual_failed_gate_never_restored a _ index failed extra⟩

theorem actual_kernel_membership_unchanged_by_nonzero_rescaling (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (k : ℕ) (state : FiniteParticleCore)
    (coefficient : ℂ) (nonzero : coefficient ≠ 0) :
    coefficient • state ∈ kernelStage a mode k ↔ state ∈ kernelStage a mode k := by
  change annihilationPower a mode k (coefficient • state) = 0 ↔
    annihilationPower a mode k state = 0
  rw [map_smul,smul_eq_zero]
  simp only [nonzero,false_or]

end AASCKleinGordon.StructuralSM.NativeOrderDeformation
