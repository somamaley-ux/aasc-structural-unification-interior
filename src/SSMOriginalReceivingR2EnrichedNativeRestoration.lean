import SSMOriginalReceivingR2PhaseOperationalAgreement

/-! Actual same-source disturbance and correction for arbitrary retained cargo,
response and sound old source. The correction restores the operational relation
proved for EVERY declared 069 word, not merely a finite selected probe list.
Original native memory is fixed; the added correction occurrences are retained.
This is a concrete joint restoration component, not equality of full histories,
least localization, physical resource estimates, or an all-original-PSM claim. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR2EnrichedNativeRestoration
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile SSMOriginalSourceRawAdmission
open SSMOriginalSourceOneModeRepair SSMOriginalReceivingR1GenericNativeSource
open SSMOriginalReceivingR2PhaseOperationalAgreement
open SSMOriginalReceivingRawResponseGrammar (RawSource)
open scoped SchwartzMap
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def disturbed (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) :=
  updateNative a s Ω n M x (perturbation mode)

def restored (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) :=
  updateNative a s Ω n M (disturbed a s Ω n M x mode) (correction a mode)

theorem actual_disturbance_executes
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode) :
    SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M
      (nativePrimitive a Ω n (perturbation mode)) x = some (disturbed a s Ω n M x mode) := by
  apply actual_native_primitive_success
  · rw [native]; exact actual_initial_native_gate a mode nonzero
  · rw [native]; exact actual_perturbation_native_guard a mode nonzero

theorem actual_correction_executes
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode) :
    SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M
      (nativePrimitive a Ω n (correction a mode)) (disturbed a s Ω n M x mode) =
        some (restored a s Ω n M x mode) := by
  apply actual_native_primitive_success
  · change NativeUseGate a (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode))
    rw [native]; exact actual_perturbed_native_gate a mode nonzero
  · change NativeGuard a (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode)) (correction a mode)
    rw [native]; exact actual_correction_native_guard a mode nonzero

theorem actual_disturbance_changes_future_eligibility
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode) :
    SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M
      (nativePrimitive a Ω n (perturbation mode)) (disturbed a s Ω n M x mode) = none := by
  apply actual_native_primitive_failure
  change ¬NativeGuard a (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode)) (perturbation mode)
  rw [native]
  exact actual_future_annihilation_guard_fails a mode nonzero

theorem actual_correction_derives_whole_operational_agreement
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode) :
    Agreement a s Ω n M (restored a s Ω n M x mode) x := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · change endpoint a (SSMOriginalSourceRawPreparation.append
        (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode)) (correction a mode)) =
      endpoint a x.base.native
    rw [native]
    change SSMOriginalSourceRawPreparation.run a (perturbation mode ++ correction a mode) (source a mode) = source a mode
    exact corrected_actual_endpoint a mode nonzero
  · have corrected : NativeUseGate a (restored a s Ω n M x mode).base.native := by
      change NativeUseGate a (SSMOriginalSourceRawPreparation.append
        (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode)) (correction a mode))
      rw [native]
      exact actual_restored_native_gate a mode nonzero
    have before : NativeUseGate a x.base.native := by
      rw [native]; exact actual_initial_native_gate a mode nonzero
    exact corrected.2.trans before.2.symm

theorem actual_joint_restoration_of_every_enriched_word
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode)
    (word : List (SSMOriginalReceivingWeylPartialPhaseUse.Operation a Ω n)) :
    (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word (restored a s Ω n M x mode)).isSome =
        (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word x).isSome ∧
      SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M word (restored a s Ω n M x mode) =
        SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M word x := by
  have same := actual_correction_derives_whole_operational_agreement a s Ω n M x mode nonzero native
  exact ⟨actual_all_phase_word_domains_agree a s Ω n M word same,
    (actual_all_phase_words_agree a s Ω n M word same).2⟩

theorem actual_boundary_cargo_response_and_original_memory_retained
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) :
    (disturbed a s Ω n M x mode).base.old = x.base.old ∧
      (restored a s Ω n M x mode).base.old = x.base.old ∧
      (restored a s Ω n M x mode).retained = x.retained ∧
      (restored a s Ω n M x mode).response = x.response ∧
      (restored a s Ω n M x mode).base.native.original = x.base.native.original :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_changed_native_lineage_is_retained
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ))
    (native : x.base.native = initialHistory a mode) :
    x.base.native.program.length = 0 ∧
      (restored a s Ω n M x mode).base.native.program.length = 3 := by
  simp only [restored,disturbed,updateNative,SSMOriginalSourceRawPreparation.append,native,
    initialHistory,perturbation,correction,List.length_append,List.length_cons,List.length_nil]
  trivial

end SSMOriginalReceivingR2EnrichedNativeRestoration
