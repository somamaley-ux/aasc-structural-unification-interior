import SSMOriginalReceivingWholeParticipation

/-! Concrete active carrier mediation for the original word/source regime.
R6 (Fields as Persistence Carriers), Def3.5 and4.1, distinguishes a carrier
that actually changes transport from a passive assigned label. Here transport
is evaluated on the ACTUAL endpoint payload; all future mixed execution
factors through that payload. A lawful perturbation changes a subsequent
request from success to failure, while correction restores the actual native
state/all native tests and preserves original memory. The role-support map is
partial over the three participating stages, not a default global field.
This supplies actual mediation/restoration data; full original R3--R5 local
domain and bounded-burden transport coverage remains a separate reception.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingR6Carrier
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingWholeRestoration SSMOriginalReceivingWholeParticipation
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawProfile

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]
attribute [local instance] Classical.propDecidable

abbrev Word := List (SourceOperation Ω n)

inductive RoleStage | before | disturbed | restored
  deriving DecidableEq, Fintype

def roleHistory (Y : ChargedSM.YukawaParameters I) : RoleStage → MixedHistory a s Ω n I
  | .before => preparedMixedHistory a s Ω n I Y
  | .disturbed => disturbedHistory a s Ω n I Y
  | .restored => restoredHistory a s Ω n I Y

def roleSupport (Y : ChargedSM.YukawaParameters I) : Set (MixedHistory a s Ω n I) :=
  Set.range (roleHistory a s Ω n I Y)

theorem actual_role_support_finite (Y : ChargedSM.YukawaParameters I) :
    (roleSupport a s Ω n I Y).Finite := Set.finite_range _

theorem actual_participating_stages_admitted (Y : ChargedSM.YukawaParameters I) (stage : RoleStage) :
    historyGate a s Ω n I (roleHistory a s Ω n I Y stage) := by
  cases stage with
  | before => exact prepared_mixed_history_gate a s Ω n I Y
  | disturbed => exact disturbed_history_gate a s Ω n I Y
  | restored => exact restored_history_gate a s Ω n I Y

def endpointPayload (history : MixedHistory a s Ω n I) : Option (RawDiagramSource a s Ω n I) :=
  runWord a s Ω n I history.program history.original

def payloadTransport (payload : Option (RawDiagramSource a s Ω n I)) (word : Word Ω n) :
    Option (RawDiagramSource a s Ω n I) := payload.bind (runWord a s Ω n I word)

theorem actual_all_future_transport_factorization (history : MixedHistory a s Ω n I)
    (word : Word Ω n) :
    payloadTransport a s Ω n I (endpointPayload a s Ω n I history) word =
      runWord a s Ω n I (history.program ++ word) history.original :=
  (run_word_append a s Ω n I history.program word history.original).symm

def restorationProfile (history : MixedHistory a s Ω n I) (word : Word Ω n) : Prop :=
  ∃ endpoint, payloadTransport a s Ω n I (endpointPayload a s Ω n I history) word = some endpoint ∧
    ∀ probe, Success a (SSMOriginalSourceRawProfile.endpoint a endpoint.native) probe ↔
      Success a (SSMOriginalSourceRawProfile.endpoint a history.original.native) probe

def burdenProfile (history : MixedHistory a s Ω n I) (word : Word Ω n) : Prop :=
  historyGate a s Ω n I (appendHistory a s Ω n I ⟨history.original, []⟩ word) ∧
    ¬historyGate a s Ω n I (appendHistory a s Ω n I history word)

structure CarrierProfile (law : LocalLaw.LocalLawParameters) where
  support : Set (MixedHistory a s Ω n I)
  standing : Prop
  identityMemory : RawDiagramSource a s Ω n I
  currentPayload : Option (RawDiagramSource a s Ω n I)
  restoration : Word Ω n → Prop
  burden : Word Ω n → Prop
  comparison : Quotient (SSMOriginalReceivingWholeContexts.profileSetoid a s Ω n I law)
  boundary : Word Ω n → Option Nat
  transport : Word Ω n → Option (RawDiagramSource a s Ω n I)

def carrier (law : LocalLaw.LocalLawParameters) (Y : ChargedSM.YukawaParameters I)
    (history : MixedHistory a s Ω n I) : CarrierProfile a s Ω n I law where
  support := roleSupport a s Ω n I Y
  standing := historyGate a s Ω n I history
  identityMemory := history.original
  currentPayload := endpointPayload a s Ω n I history
  restoration := restorationProfile a s Ω n I history
  burden := burdenProfile a s Ω n I history
  comparison := Quotient.mk _ history
  boundary := fun word => historyFirstFailure a s Ω n I (appendHistory a s Ω n I history word)
  transport := payloadTransport a s Ω n I (endpointPayload a s Ω n I history)

def partialAssignment (law : LocalLaw.LocalLawParameters) (Y : ChargedSM.YukawaParameters I)
    (history : MixedHistory a s Ω n I) : Option (CarrierProfile a s Ω n I law) :=
  if history ∈ roleSupport a s Ω n I Y then some (carrier a s Ω n I law Y history) else none

theorem actual_partial_assignment_on_participating_stage (law : LocalLaw.LocalLawParameters)
    (Y : ChargedSM.YukawaParameters I) (stage : RoleStage) :
    partialAssignment a s Ω n I law Y (roleHistory a s Ω n I Y stage) =
      some (carrier a s Ω n I law Y (roleHistory a s Ω n I Y stage)) := by
  apply if_pos
  exact ⟨stage, rfl⟩

theorem no_default_assignment_outside_support (law : LocalLaw.LocalLawParameters)
    (Y : ChargedSM.YukawaParameters I) (history : MixedHistory a s Ω n I)
    (outside : history ∉ roleSupport a s Ω n I Y) : partialAssignment a s Ω n I law Y history = none :=
  if_neg outside

theorem actual_prepared_payload_transport (Y : ChargedSM.YukawaParameters I) :
    payloadTransport a s Ω n I (endpointPayload a s Ω n I (preparedMixedHistory a s Ω n I Y))
      (disturbanceWord Ω n) = some (disturbedSource a s Ω n I Y) := by
  simp [payloadTransport, endpointPayload, preparedMixedHistory, disturbanceWord,
    runWord, actual_perturbation_step]

theorem actual_disturbed_payload_transport_failure (Y : ChargedSM.YukawaParameters I) :
    payloadTransport a s Ω n I (endpointPayload a s Ω n I (disturbedHistory a s Ω n I Y))
      (disturbanceWord Ω n) = none := by
  unfold payloadTransport endpointPayload
  rw [disturbed_actual_endpoint]
  simp [disturbanceWord, runWord, actual_repeat_perturbation_fails]

theorem actual_carrier_modification_changes_transport (law : LocalLaw.LocalLawParameters)
    (Y : ChargedSM.YukawaParameters I) :
    (carrier a s Ω n I law Y (preparedMixedHistory a s Ω n I Y)).standing ∧
    (carrier a s Ω n I law Y (disturbedHistory a s Ω n I Y)).standing ∧
    (carrier a s Ω n I law Y (preparedMixedHistory a s Ω n I Y)).identityMemory =
      (carrier a s Ω n I law Y (disturbedHistory a s Ω n I Y)).identityMemory ∧
    (carrier a s Ω n I law Y (preparedMixedHistory a s Ω n I Y)).transport (disturbanceWord Ω n) ≠
      (carrier a s Ω n I law Y (disturbedHistory a s Ω n I Y)).transport (disturbanceWord Ω n) := by
  refine ⟨prepared_mixed_history_gate a s Ω n I Y, disturbed_history_gate a s Ω n I Y, rfl, ?_⟩
  intro same
  change payloadTransport a s Ω n I (endpointPayload a s Ω n I (preparedMixedHistory a s Ω n I Y))
      (disturbanceWord Ω n) =
    payloadTransport a s Ω n I (endpointPayload a s Ω n I (disturbedHistory a s Ω n I Y))
      (disturbanceWord Ω n) at same
  rw [actual_prepared_payload_transport, actual_disturbed_payload_transport_failure] at same
  simp at same

theorem actual_carrier_burden_is_standing_relevant (Y : ChargedSM.YukawaParameters I) :
    burdenProfile a s Ω n I (disturbedHistory a s Ω n I Y) (disturbanceWord Ω n) := by
  have contrast := actual_whole_positive_role_contrast a s Ω n I Y
  constructor
  · exact (SSMOriginalReceivingWholeContexts.actual_qualification_iff a s Ω n I _ _).mp contrast.2.2.1
  · intro positive
    exact contrast.2.2.2 ((SSMOriginalReceivingWholeContexts.actual_qualification_iff a s Ω n I _ _).mpr positive)

theorem actual_carrier_correction_restores_all_native_tests (Y : ChargedSM.YukawaParameters I) :
    restorationProfile a s Ω n I (disturbedHistory a s Ω n I Y) (correctionWord a Ω n) := by
  refine ⟨restoredSource a s Ω n I Y, ?_, ?_⟩
  · rw [actual_all_future_transport_factorization]
    exact restored_actual_endpoint a s Ω n I Y
  · exact restored_all_future_native_tests a s Ω n I Y

end SSMOriginalReceivingR6Carrier
