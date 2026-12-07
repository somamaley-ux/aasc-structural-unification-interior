import SSMNativeAnnihilationOrder

/-! Actual normalized creation is a section of native annihilation on ALL K1.
No vacuum-line identification or finite-mode carrier restriction is used.
The section is computed by the original two-operation correction word.
These are operator and raw-use receiving squares, not inherited MGN admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.NativeOrderDeformation
open AASCKleinGordon SSMOriginalSourceOneModeRepair SSMOriginalSourceRawPreparation
open scoped SchwartzMap

theorem actual_annihilation_creation_on_kernel (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (state : FiniteParticleCore) (atKernel : annihilationCore a mode state = 0) :
    annihilationCore a mode (creationCore mode state) = contraction a mode • state := by
  have h := congrArg (fun L : FiniteParticleCore →ₗ[ℂ] FiniteParticleCore => L state)
    (mixed_CCR_core a mode mode)
  simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_coe,id_eq,atKernel,map_zero,add_zero,zero_add,contraction] using h

def normalizedCreation (a : Parameters) (mode : 𝓢(Momentum,ℂ)) :
    FiniteParticleCore →ₗ[ℂ] FiniteParticleCore :=
  (contraction a mode)⁻¹ • creationCore mode

theorem actual_normalized_creation_right_inverse (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (nonzero : mode ≠ 0) (state : FiniteParticleCore)
    (atKernel : annihilationCore a mode state = 0) :
    annihilationCore a mode (normalizedCreation a mode state) = state := by
  change annihilationCore a mode ((contraction a mode)⁻¹ • creationCore mode state) = state
  rw [map_smul,actual_annihilation_creation_on_kernel a mode state atKernel,
    smul_smul,inv_mul_cancel₀ (contraction_nonzero a mode nonzero),one_smul]

def creationSection (a : Parameters) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0) :
    kernelStage a mode 1 →ₗ[ℂ] kernelStage a mode 2 where
  toFun state := ⟨normalizedCreation a mode state.val,by
    change annihilationCore a mode
      (annihilationCore a mode (normalizedCreation a mode state.val)) = 0
    rw [actual_normalized_creation_right_inverse a mode nonzero state.val state.property]
    exact state.property⟩
  map_add' left right := by
    apply Subtype.ext
    exact map_add (normalizedCreation a mode) left.val right.val
  map_smul' coefficient state := by
    apply Subtype.ext
    exact map_smul (normalizedCreation a mode) coefficient state.val

theorem actual_lowering_section (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (nonzero : mode ≠ 0) (state : kernelStage a mode 1) :
    lowering a mode 1 (creationSection a mode nonzero state) = state := by
  apply Subtype.ext
  exact actual_normalized_creation_right_inverse a mode nonzero state.val state.property

theorem actual_lowering_surjective (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (nonzero : mode ≠ 0) : Function.Surjective (lowering a mode 1) := by
  intro state
  exact ⟨creationSection a mode nonzero state,actual_lowering_section a mode nonzero state⟩

theorem actual_lowering_kernel (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (state : kernelStage a mode 2) :
    lowering a mode 1 state = 0 ↔ state.val ∈ kernelStage a mode 1 := by
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact h

theorem actual_section_is_original_correction (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (state : FiniteParticleCore) :
    run a (correction a mode) state = normalizedCreation a mode state := rfl

theorem actual_section_vacuum_is_original_source (a : Parameters) (mode : 𝓢(Momentum,ℂ)) :
    normalizedCreation a mode vacuumCore = source a mode := rfl

theorem actual_section_nonzero (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (nonzero : mode ≠ 0) (state : kernelStage a mode 1) (occupied : state.val ≠ 0) :
    normalizedCreation a mode state.val ≠ 0 := by
  intro h
  have eq := actual_normalized_creation_right_inverse a mode nonzero state.val state.property
  rw [h,map_zero] at eq
  exact occupied eq.symm

theorem actual_section_not_first_kernel (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (nonzero : mode ≠ 0) (state : kernelStage a mode 1) (occupied : state.val ≠ 0) :
    normalizedCreation a mode state.val ∉ kernelStage a mode 1 := by
  change annihilationCore a mode (normalizedCreation a mode state.val) ≠ 0
  rw [actual_normalized_creation_right_inverse a mode nonzero state.val state.property]
  exact occupied

theorem actual_section_correction_has_no_failure (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (nonzero : mode ≠ 0) (state : kernelStage a mode 1) (occupied : state.val ≠ 0) :
    firstZero a (correction a mode) state.val = none := by
  apply (no_failure_iff_terminal_nonzero a _ _ occupied).mpr
  rw [actual_section_is_original_correction]
  exact actual_section_nonzero a mode nonzero state occupied

theorem actual_section_two_annihilations_first_failure (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (state : kernelStage a mode 1) (occupied : state.val ≠ 0) :
    firstZero a [.annihilate mode,.annihilate mode]
      (normalizedCreation a mode state.val) = some 1 := by
  classical
  simp only [firstZero,step,
    actual_normalized_creation_right_inverse a mode nonzero state.val state.property,
    occupied,ite_false]
  change (if annihilationCore a mode state.val = 0 then some 0
    else Option.map Nat.succ (firstZero a [] (annihilationCore a mode state.val))).map Nat.succ = some 1
  rw [show annihilationCore a mode state.val = 0 from state.property]
  rfl

end AASCKleinGordon.StructuralSM.NativeOrderDeformation
