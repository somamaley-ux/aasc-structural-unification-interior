import SSMOriginalSourceOneModeRepair

/-! Native order data on the FULL original finite-particle core, before Higgs
or Yukawa coordinates. K1 contains every state annihilated by the selected
native probe, including orthogonal excitations; it is NOT identified with a
vacuum line. No finite single-mode invariant subspace is imposed. These actual
operator-kernel arrows are lower response-order data, not a declaration that
the full inherited SR7/MGN witness-slot identification has been supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASCKleinGordon.StructuralSM.NativeOrderDeformation
open AASCKleinGordon SSMOriginalSourceOneModeRepair
open scoped SchwartzMap

def annihilationPower (a : Parameters) (mode : 𝓢(Momentum,ℂ)) :
    ℕ → FiniteParticleCore →ₗ[ℂ] FiniteParticleCore
  | 0 => LinearMap.id
  | k+1 => (annihilationCore a mode).comp (annihilationPower a mode k)

def kernelStage (a : Parameters) (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    Submodule ℂ FiniteParticleCore := LinearMap.ker (annihilationPower a mode k)

theorem actual_kernel_stage_zero (a : Parameters) (mode : 𝓢(Momentum,ℂ)) :
    kernelStage a mode 0 = ⊥ := by
  ext state
  change state = 0 ↔ state ∈ (⊥ : Submodule ℂ FiniteParticleCore)
  simp only [Submodule.mem_bot]

theorem actual_kernel_stage_nested (a : Parameters) (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    kernelStage a mode k ≤ kernelStage a mode (k+1) := by
  intro state atStage
  change annihilationCore a mode (annihilationPower a mode k state) = 0
  change annihilationPower a mode k state = 0 at atStage
  rw [atStage,map_zero]

theorem actual_kernel_filtration_monotone (a : Parameters) (mode : 𝓢(Momentum,ℂ)) :
    Monotone (kernelStage a mode) :=
  monotone_nat_of_le_succ (actual_kernel_stage_nested a mode)

theorem actual_annihilation_power_commutes (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (k : ℕ) (state : FiniteParticleCore) :
    annihilationPower a mode k (annihilationCore a mode state) =
      annihilationCore a mode (annihilationPower a mode k state) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change annihilationCore a mode (annihilationPower a mode k (annihilationCore a mode state)) =
        annihilationCore a mode (annihilationCore a mode (annihilationPower a mode k state))
      rw [ih]

def lowering (a : Parameters) (mode : 𝓢(Momentum,ℂ)) (k : ℕ) :
    kernelStage a mode (k+1) →ₗ[ℂ] kernelStage a mode k where
  toFun state := ⟨annihilationCore a mode state.val,by
    change annihilationPower a mode k (annihilationCore a mode state.val) = 0
    rw [actual_annihilation_power_commutes]
    exact state.property⟩
  map_add' left right := by
    apply Subtype.ext
    exact map_add (annihilationCore a mode) left.val right.val
  map_smul' coefficient state := by
    apply Subtype.ext
    exact map_smul (annihilationCore a mode) coefficient state.val

theorem actual_lowering_is_original_operator (a : Parameters) (mode : 𝓢(Momentum,ℂ))
    (k : ℕ) (state : kernelStage a mode (k+1)) :
    (lowering a mode k state : FiniteParticleCore) = annihilationCore a mode state.val := rfl

theorem actual_vacuum_is_first_kernel_member (a : Parameters) (mode : 𝓢(Momentum,ℂ)) :
    vacuumCore ∈ kernelStage a mode 1 := annihilationCore_vacuum_zero a mode

theorem actual_occupied_source_is_second_kernel_member (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0) :
    source a mode ∈ kernelStage a mode 2 := by
  change annihilationCore a mode (annihilationCore a mode (source a mode)) = 0
  rw [annihilate_source a mode nonzero,annihilationCore_vacuum_zero]

theorem actual_occupied_source_is_not_first_kernel_member (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0) :
    source a mode ∉ kernelStage a mode 1 := by
  change annihilationCore a mode (source a mode) ≠ 0
  rw [annihilate_source a mode nonzero]
  exact vacuum_nonzero mode nonzero

theorem actual_first_two_kernel_inclusions_are_strict (a : Parameters)
    (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0) :
    kernelStage a mode 0 < kernelStage a mode 1 ∧
      kernelStage a mode 1 < kernelStage a mode 2 := by
  constructor
  · refine lt_iff_le_not_ge.mpr ⟨actual_kernel_stage_nested a mode 0,?_⟩
    intro collapse
    have atZero := collapse (actual_vacuum_is_first_kernel_member a mode)
    change vacuumCore = 0 at atZero
    exact vacuum_nonzero mode nonzero atZero
  · refine lt_iff_le_not_ge.mpr ⟨actual_kernel_stage_nested a mode 1,?_⟩
    intro collapse
    exact actual_occupied_source_is_not_first_kernel_member a mode nonzero
      (collapse (actual_occupied_source_is_second_kernel_member a mode nonzero))

end AASCKleinGordon.StructuralSM.NativeOrderDeformation
