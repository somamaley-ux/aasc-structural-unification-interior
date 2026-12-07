import SSMOriginalSourceRawPreparation

/-!
An explicit same-grammar prospective burden and two-step correction witness.
The coefficient is the actual accepted CCR contraction, not an admission flag.
Every finite word remains available as a test. Correction restores the actual
source state before failure; it never repairs an already zero occurrence.
This supplies concrete neutral operands, not full original RPI/SM admission.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped SchwartzMap

namespace SSMOriginalSourceOneModeRepair

open AASCKleinGordon SSMOriginalSourceRawPreparation

def contraction (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : ℂ :=
  inner ℂ (oneParticleSchwartzToHilbert a mode) (oneParticleSchwartzToHilbert a mode)

theorem contraction_nonzero (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    contraction a mode ≠ 0 := by
  intro hz
  have hmode : oneParticleSchwartzToHilbert a mode = 0 := by
    exact inner_self_eq_zero.mp hz
  apply hm
  apply oneParticleSchwartz_injective a
  simpa only [map_zero] using hmode

def source (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : FiniteParticleCore :=
  (contraction a mode)⁻¹ • creationCore mode vacuumCore

theorem vacuum_nonzero (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    vacuumCore ≠ 0 := by
  intro hz
  apply creationCore_vacuum_nonzero mode hm
  rw [hz, map_zero]

theorem source_nonzero (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    source a mode ≠ 0 :=
  smul_ne_zero (inv_ne_zero (contraction_nonzero a mode hm))
    (creationCore_vacuum_nonzero mode hm)

theorem annihilate_created_vacuum (a : Parameters) (mode : 𝓢(Momentum, ℂ)) :
    annihilationCore a mode (creationCore mode vacuumCore) =
      contraction a mode • vacuumCore := by
  have h := congrArg (fun L : FiniteParticleCore →ₗ[ℂ] FiniteParticleCore => L vacuumCore)
    (mixed_CCR_core a mode mode)
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, annihilationCore_vacuum_zero, map_zero, add_zero,
    contraction] using h

theorem annihilate_source (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    annihilationCore a mode (source a mode) = vacuumCore := by
  rw [source, map_smul, annihilate_created_vacuum, smul_smul,
    inv_mul_cancel₀ (contraction_nonzero a mode hm), one_smul]

def perturbation (mode : 𝓢(Momentum, ℂ)) : List Operation := [.annihilate mode]

def correction (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : List Operation :=
  [.create mode, .scale (contraction a mode)⁻¹]

theorem perturbation_success (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    Success a (source a mode) (perturbation mode) := by
  simpa only [Success, perturbation, run, step, annihilate_source a mode hm] using
    vacuum_nonzero mode hm

theorem perturbation_actual_endpoint (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) : run a (perturbation mode) (source a mode) = vacuumCore :=
  annihilate_source a mode hm

theorem actual_prospective_loss (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    perturbation mode ∈ lostCapability a (source a mode) vacuumCore := by
  constructor
  · exact perturbation_success a mode hm
  · simp [capability, Success, perturbation, run, step, annihilationCore_vacuum_zero]

theorem correction_restores_source (a : Parameters) (mode : 𝓢(Momentum, ℂ)) :
    run a (correction a mode) vacuumCore = source a mode := rfl

theorem corrected_actual_endpoint (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    run a (perturbation mode ++ correction a mode) (source a mode) = source a mode := by
  rw [run_append, perturbation_actual_endpoint a mode hm, correction_restores_source]

theorem corrected_all_word_tests (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    ∀ word, Success a (run a (perturbation mode ++ correction a mode) (source a mode)) word ↔
      Success a (source a mode) word :=
  same_actual_state_same_all_word_tests a _ _ (corrected_actual_endpoint a mode hm)

theorem corrected_no_actual_failure (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    firstZero a (perturbation mode ++ correction a mode) (source a mode) = none := by
  apply (no_failure_iff_terminal_nonzero a _ _ (source_nonzero a mode hm)).mpr
  rw [corrected_actual_endpoint a mode hm]
  exact source_nonzero a mode hm

inductive RepairStage | before | created | restored

def correctionPrefix (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : RepairStage → List Operation
  | .before => []
  | .created => [.create mode]
  | .restored => correction a mode

theorem correction_window_bound (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (stage : RepairStage) : (correctionPrefix a mode stage).length ≤ 2 := by
  cases stage <;> simp [correctionPrefix, correction]

theorem correction_window_nonzero (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) (stage : RepairStage) :
    run a (correctionPrefix a mode stage) vacuumCore ≠ 0 := by
  cases stage with
  | before => exact vacuum_nonzero mode hm
  | created => exact creationCore_vacuum_nonzero mode hm
  | restored => exact source_nonzero a mode hm

theorem actual_failed_endpoint (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    run a (perturbation mode ++ perturbation mode) (source a mode) = 0 := by
  rw [run_append, perturbation_actual_endpoint a mode hm]
  exact annihilationCore_vacuum_zero a mode

theorem actual_first_failure (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    firstZero a (perturbation mode ++ perturbation mode) (source a mode) = some 1 := by
  classical
  simp [perturbation, firstZero, step, annihilate_source a mode hm,
    vacuum_nonzero mode hm, annihilationCore_vacuum_zero]

theorem failed_occurrence_never_repaired (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) (extra : List Operation) :
    run a ((perturbation mode ++ perturbation mode) ++ extra) (source a mode) = 0 ∧
      firstZero a ((perturbation mode ++ perturbation mode) ++ extra)
        (source a mode) = some 1 :=
  ⟨actual_zero_cannot_be_repaired a _ _ _ (actual_failed_endpoint a mode hm),
    first_zero_retained_under_append a _ _ _ _ (actual_first_failure a mode hm)⟩

end SSMOriginalSourceOneModeRepair
