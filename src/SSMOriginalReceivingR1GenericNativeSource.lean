import SSMOriginalReceivingR1MinimalRealization
import SSMOriginalReceivingPersistence

/-! The constructive original R1 source reception is not restricted to a flat
prepared old chart or a particular charged cargo. ANY actual sound old source,
literal original one-particle native preparation, and arbitrary retained cargo
and response admit the original annihilation consequence witness. Nonzero mode,
raw native equality and networkSound are typed raw operands, not standing,
MinReal, compatibility or source-admission certificates. Main populated sources
derive these operands. Added phase questions are not needed for this witness. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR1GenericNativeSource
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission SSMOriginalSourceOneModeRepair
open SSMOriginalReceivingRawResponseGrammar (RawSource baseStep)
open SSMOriginalReceivingWeylPartialPhaseUse (Operation execute firstFailure)
open SSMOriginalReceivingR1MinimalRealization
open scoped SchwartzMap
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def updateNative (x : RawSource a s Ω n (FockHilbert a) M)
    (word : List SSMOriginalSourceRawPreparation.Operation) : RawSource a s Ω n (FockHilbert a) M :=
  {x with base := {x.base with native := SSMOriginalSourceRawPreparation.append x.base.native word}}

def nativePrimitive (word : List SSMOriginalSourceRawPreparation.Operation) : Operation a Ω n :=
  .original (.legacy (.native word))

theorem actual_native_primitive_success
    (x : RawSource a s Ω n (FockHilbert a) M) (word : List SSMOriginalSourceRawPreparation.Operation)
    (positive : NativeUseGate a x.base.native) (guard : NativeGuard a x.base.native word) :
    execute a s Ω n M (nativePrimitive a Ω n word) x = some (updateNative a s Ω n M x word) := by
  simp only [nativePrimitive,execute,SSMOriginalReceivingRawResponseGrammar.execute,baseStep,
    if_pos (And.intro positive guard),Option.map_some,updateNative]

theorem actual_native_primitive_failure
    (x : RawSource a s Ω n (FockHilbert a) M) (word : List SSMOriginalSourceRawPreparation.Operation)
    (unguarded : ¬NativeGuard a x.base.native word) :
    execute a s Ω n M (nativePrimitive a Ω n word) x = none := by
  have excluded : ¬(NativeUseGate a x.base.native ∧ NativeGuard a x.base.native word) :=
    fun admitted => unguarded admitted.2
  simp only [nativePrimitive,execute,SSMOriginalReceivingRawResponseGrammar.execute,baseStep,
    if_neg excluded,Option.map_none]

theorem actual_sound_source_with_original_native_preparation_carries_R1
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode)
    (sound : networkSound a s Ω n x.base.old.data) : RealizedPersistence a s Ω n M x := by
  let step := nativePrimitive a Ω n (perturbation mode)
  have originalGate : NativeUseGate a x.base.native := by
    rw [native]
    exact actual_initial_native_gate a mode nonzero
  have originalGuard : NativeGuard a x.base.native (perturbation mode) := by
    rw [native]
    exact actual_perturbation_native_guard a mode nonzero
  have first := actual_native_primitive_success a s Ω n M x (perturbation mode) originalGate originalGuard
  have afterGate : NativeUseGate a (updateNative a s Ω n M x (perturbation mode)).base.native := by
    change NativeUseGate a (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode))
    rw [native]
    exact actual_perturbed_native_gate a mode nonzero
  have afterGuard : ¬NativeGuard a (updateNative a s Ω n M x (perturbation mode)).base.native (perturbation mode) := by
    change ¬NativeGuard a (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode)) (perturbation mode)
    rw [native]
    exact actual_future_annihilation_guard_fails a mode nonzero
  have second := actual_native_primitive_failure a s Ω n M
    (updateNative a s Ω n M x (perturbation mode)) (perturbation mode) afterGuard
  have rawGate : SSMOriginalReceivingRawResponseGrammar.gate a s Ω n (FockHilbert a) M x := ⟨originalGate,sound⟩
  have firstIndex : firstFailure a s Ω n M [step] x = none := by
    simp only [firstFailure,show execute a s Ω n M step x = some _ from first,Option.map_none]
  have secondIndex : firstFailure a s Ω n M ([step] ++ [step]) x = some 1 := by
    simp only [List.cons_append,List.nil_append,firstFailure,
      show execute a s Ω n M step x = some _ from first,
      show execute a s Ω n M step (updateNative a s Ω n M x (perturbation mode)) = none from second,
      Option.map_some]
  refine ⟨actual_original_R1_minimal_realization_duties a s Ω n M x,[step],[step],?_,?_,?_,?_⟩
  · exact ⟨rawGate,rfl⟩
  · exact ⟨rawGate,firstIndex⟩
  · exact ⟨rawGate,firstIndex⟩
  · intro admitted
    have noFailure := admitted.2
    change SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M ([step] ++ [step]) x = Option.none at noFailure
    rw [secondIndex] at noFailure
    cases noFailure

end SSMOriginalReceivingR1GenericNativeSource
