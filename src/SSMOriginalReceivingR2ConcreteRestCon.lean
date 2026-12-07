import SSMOriginalReceivingR2EnrichedNativeRestoration

/-! Concrete receiving of the restorative-continuation component of current
physical R2 Definition 2.8 and the joint roles in Definition 8.1 (PDF7,12).
All displayed duties are CONCLUSIONS on one actual source and its two actual
native updates. They are not raw inputs or a presumed original admission
certificate. The boundary port here is the retained old chart/cargo/response;
the original native preparation is the identity anchor. Native program memory
is retained independently. Restoration means the actual future operational
relation, not erasure of lineage or equality of complete histories. This is a
sufficient constructed restoration protocol for the declared 069 regime. It
does not identify the full original physical localization equivalence, least
R3 locus, complete FD class, or all PSM admitted probes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR2ConcreteRestCon
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.OperationalSR
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission SSMOriginalSourceOneModeRepair
open SSMOriginalReceivingRawResponseGrammar (RawSource gate)
open SSMOriginalReceivingR1GenericNativeSource
open SSMOriginalReceivingR1MinimalRealization
open SSMOriginalReceivingR2PhaseOperationalAgreement
open SSMOriginalReceivingR2EnrichedNativeRestoration
open scoped SchwartzMap
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

abbrev Word := List (SSMOriginalReceivingWeylPartialPhaseUse.Operation a Ω n)

def BoundaryAgrees (left right : RawSource a s Ω n (FockHilbert a) M) : Prop :=
  left.base.old = right.base.old ∧ left.retained = right.retained ∧ left.response = right.response

def restorationProgram (mode : 𝓢(Momentum,ℂ)) : Word a Ω n :=
  [nativePrimitive a Ω n (perturbation mode),nativePrimitive a Ω n (correction a mode)]

structure ConcreteRestCon (x : RawSource a s Ω n (FockHilbert a) M)
    (mode : 𝓢(Momentum,ℂ)) : Prop where
  persistence : RealizedPersistence a s Ω n M x
  initialStanding : gate a s Ω n (FockHilbert a) M x
  disturbedStanding : gate a s Ω n (FockHilbert a) M (disturbed a s Ω n M x mode)
  restoredStanding : gate a s Ω n (FockHilbert a) M (restored a s Ω n M x mode)
  disturbanceExecutes : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M
    (nativePrimitive a Ω n (perturbation mode)) x = some (disturbed a s Ω n M x mode)
  correctionExecutes : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M
    (nativePrimitive a Ω n (correction a mode)) (disturbed a s Ω n M x mode) =
      some (restored a s Ω n M x mode)
  actualBurden : SSMOriginalReceivingWeylPartialPhaseUse.execute a s Ω n M
    (nativePrimitive a Ω n (perturbation mode)) (disturbed a s Ω n M x mode) = none
  disturbedBoundary : BoundaryAgrees a s Ω n M (disturbed a s Ω n M x mode) x
  restoredBoundary : BoundaryAgrees a s Ω n M (restored a s Ω n M x mode) x
  sameOriginalIdentity : (disturbed a s Ω n M x mode).base.native.original = x.base.native.original ∧
    (restored a s Ω n M x mode).base.native.original = x.base.native.original
  restoredOperationalRoles : Agreement a s Ω n M (restored a s Ω n M x mode) x
  everyFutureRole : ∀ word : Word a Ω n,
    ResultAgreement a s Ω n M
      (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word (restored a s Ω n M x mode))
      (SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M word x) ∧
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M word (restored a s Ω n M x mode) =
      SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M word x
  retainedCorrectionLineage : x.base.native.program.length = 0 ∧
    (restored a s Ω n M x mode).base.native.program.length = 3
  originalFailureRetained : ∀ (program extra : Word a Ω n) (index : ℕ),
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M program x = some index →
    SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M (program ++ extra) x = some index ∧
      ¬status a s Ω n M x (program ++ extra)

theorem actual_sound_native_source_has_concrete_restorative_constraints
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode)
    (sound : networkSound a s Ω n x.base.old.data) : ConcreteRestCon a s Ω n M x mode := by
  have initial : NativeUseGate a x.base.native := by
    rw [native]; exact actual_initial_native_gate a mode nonzero
  have intermediate : NativeUseGate a (disturbed a s Ω n M x mode).base.native := by
    change NativeUseGate a (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode))
    rw [native]; exact actual_perturbed_native_gate a mode nonzero
  have final : NativeUseGate a (restored a s Ω n M x mode).base.native := by
    change NativeUseGate a (SSMOriginalSourceRawPreparation.append
      (SSMOriginalSourceRawPreparation.append x.base.native (perturbation mode)) (correction a mode))
    rw [native]; exact actual_restored_native_gate a mode nonzero
  have agreement := actual_correction_derives_whole_operational_agreement a s Ω n M x mode nonzero native
  refine ⟨actual_sound_source_with_original_native_preparation_carries_R1 a s Ω n M x mode nonzero native sound,
    ⟨initial,sound⟩,⟨intermediate,sound⟩,⟨final,sound⟩,
    actual_disturbance_executes a s Ω n M x mode nonzero native,
    actual_correction_executes a s Ω n M x mode nonzero native,
    actual_disturbance_changes_future_eligibility a s Ω n M x mode nonzero native,
    ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,agreement,
    fun word => actual_all_phase_words_agree a s Ω n M word agreement,
    actual_changed_native_lineage_is_retained a s Ω n M x mode native,?_⟩
  intro program extra index failed
  have retained := SSMOriginalReceivingPhaseHistories.actual_first_failure_never_erased
    a s Ω n M program extra x index failed
  refine ⟨retained,?_⟩
  intro admitted
  have noFailure := admitted.2
  change SSMOriginalReceivingWeylPartialPhaseUse.firstFailure a s Ω n M (program ++ extra) x = Option.none at noFailure
  rw [retained] at noFailure
  cases noFailure

theorem actual_joint_restoration_is_same_original_history
    (x : RawSource a s Ω n (FockHilbert a) M) (mode : 𝓢(Momentum,ℂ)) (nonzero : mode ≠ 0)
    (native : x.base.native = initialHistory a mode)
    (sound : networkSound a s Ω n x.base.old.data) :
    SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M (restorationProgram a Ω n mode) x =
        some (restored a s Ω n M x mode) ∧
      status a s Ω n M x (restorationProgram a Ω n mode) := by
  have protocol := actual_sound_native_source_has_concrete_restorative_constraints a s Ω n M x mode nonzero native sound
  have endpoint : SSMOriginalReceivingWeylPartialPhaseUse.run a s Ω n M (restorationProgram a Ω n mode) x =
      some (restored a s Ω n M x mode) := by
    simp only [restorationProgram,SSMOriginalReceivingWeylPartialPhaseUse.run,
      protocol.disturbanceExecutes,protocol.correctionExecutes,Option.bind_some]
  exact ⟨endpoint,protocol.initialStanding,
    (SSMOriginalReceivingPhaseHistories.actual_no_failure_iff_endpoint a s Ω n M _ x).mpr ⟨_,endpoint⟩⟩

end SSMOriginalReceivingR2ConcreteRestCon
