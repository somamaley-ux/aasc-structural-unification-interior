import SSMOriginalSourceConcretePreparedWitness

/-!
Forward operational reception of the persistence clauses, on the actual raw
preparation source. Source: Persistence-Regime Realization under AASC,
version DOI20090607, PDF5--6 Definitions3.1--3.10, PDF8 Theorem6.3 and PDF9
Proposition7.1: irreversibility is nonerasable same-act failure/consequence,
not a strictly increasing occurrence counter. Lawful lineage here is actual
word append; its gate/guard and source memory are derived from execution.
The role participation witness changes an actual future lawful-use verdict.
No desired standing/admission/compatibility certificate is an input.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped SchwartzMap

namespace SSMOriginalReceivingPersistence

open AASCKleinGordon SSMOriginalSourceRawPreparation
open SSMOriginalSourceOneModeRepair SSMOriginalSourceRawProfile
open SSMOriginalSourceRawAdmission SSMOriginalSourceRawTransport
attribute [local instance] Classical.propDecidable

abbrev Word := List Operation

/-- Same evaluated lineage permits carry-forward, not erasure/reset of its
recorded word. Original source memory is retained separately. -/
def SameLineage (before after : History) : Prop :=
  ∃ word : Word, after = append before word

def LawfulUpdate (a : Parameters) (history : History) (word : Word) : Prop :=
  NativeUseGate a history ∧ NativeGuard a history word

/-- The original non-repairability role at this explicit word source:
standing failure and its original occurrence cannot be erased along the same
evaluated lineage. This does not assert that successful state maps are injective
or that correction before failure is forbidden. -/
def IrrevD (a : Parameters) : Prop :=
  ∀ before after : History, SameLineage before after →
    (¬NativeUseGate a before → ¬NativeUseGate a after) ∧
    (∀ index, failureReadout a before = some index →
      failureReadout a after = some index)

theorem actual_irrevD (a : Parameters) : IrrevD a := by
  intro before after lineage
  obtain ⟨word, rfl⟩ := lineage
  constructor
  · intro failed positive
    exact failed ((native_gate_append_square a before word).mp positive).1
  · intro index failed
    exact append_retains_failed_occurrence a before word index failed

theorem lawful_update_retains_gate (a : Parameters) (history : History) (word : Word)
    (lawful : LawfulUpdate a history word) : NativeUseGate a (append history word) :=
  (native_gate_append_square a history word).mpr lawful

theorem lawful_update_retains_original (history : History) (word : Word) :
    (append history word).original = history.original := rfl

theorem same_lineage_retains_original (before after : History)
    (lineage : SameLineage before after) : after.original = before.original := by
  obtain ⟨word, rfl⟩ := lineage
  rfl

theorem same_lineage_transitive (first middle last : History)
    (one : SameLineage first middle) (two : SameLineage middle last) :
    SameLineage first last := by
  obtain ⟨left, rfl⟩ := one
  obtain ⟨right, rfl⟩ := two
  refine ⟨left ++ right, ?_⟩
  simp [append, List.append_assoc]

theorem scalar_transport_retains_lineage (coefficient : ℂˣ) (before after : History)
    (lineage : SameLineage before after) :
    SameLineage (transportHistory coefficient before) (transportHistory coefficient after) := by
  obtain ⟨word, rfl⟩ := lineage
  exact ⟨word, rfl⟩

theorem scalar_transport_retains_lawful_update (a : Parameters) (coefficient : ℂˣ)
    (history : History) (word : Word) :
    LawfulUpdate a (transportHistory coefficient history) word ↔ LawfulUpdate a history word := by
  unfold LawfulUpdate
  rw [native_gate_transport, native_guard_transport]

theorem scalar_transport_retains_failed_occurrence (a : Parameters) (coefficient : ℂˣ)
    (history : History) (index : Nat) :
    failureReadout a (transportHistory coefficient history) = some index ↔
      failureReadout a history = some index := by rw [failure_transport]

/-- A sufficient, operationally active witness for the source's non-degenerate
standing-bearing participation: actual lawful continuation changes which next
use remains lawful. A change of counter alone cannot satisfy this predicate. -/
def ActiveParticipation (a : Parameters) (history : History) (word probe : Word) : Prop :=
  LawfulUpdate a history word ∧
  NativeGuard a history probe ∧ ¬NativeGuard a (append history word) probe

theorem actual_role_participation (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    ActiveParticipation a (initialHistory a mode) (perturbation mode) (perturbation mode) :=
  ⟨⟨actual_initial_native_gate a mode hm, actual_perturbation_native_guard a mode hm⟩,
    actual_perturbation_native_guard a mode hm,
    actual_future_annihilation_guard_fails a mode hm⟩

/-- The participation is also visible on the already constructed full native
role quotient, without selecting a representative of that quotient. -/
theorem actual_quotient_role_participation (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) :
    let role : ProfileClass a := Quotient.mk _ (initialHistory a mode)
    nativeGateClass a role ∧ nativeGuardClass a (perturbation mode) role ∧
      nativeGateClass a (continueClass a (perturbation mode) role) ∧
      ¬nativeGuardClass a (perturbation mode) (continueClass a (perturbation mode) role) := by
  exact ⟨actual_initial_native_gate a mode hm, actual_perturbation_native_guard a mode hm,
    actual_perturbed_native_gate a mode hm, actual_future_annihilation_guard_fails a mode hm⟩

def keptHistory (a : Parameters) (mode : 𝓢(Momentum, ℂ)) : History :=
  append (initialHistory a mode) [.scale 1]

/-- A source-memory/count/old-failure trace, with the active future use omitted. -/
def traceOnlyOutput (a : Parameters) (history : History) :=
  (history.original, history.program.length, failureReadout a history)

theorem kept_native_gate (a : Parameters) (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    NativeUseGate a (keptHistory a mode) := by
  simp [NativeUseGate, failureReadout, keptHistory, initialHistory, append,
    firstZero, step, source_nonzero a mode hm]

theorem kept_future_annihilation_guard (a : Parameters) (mode : 𝓢(Momentum, ℂ))
    (hm : mode ≠ 0) : NativeGuard a (keptHistory a mode) (perturbation mode) := by
  simp [NativeGuard, endpoint, keptHistory, initialHistory, append, perturbation,
    run, step, firstZero, annihilate_source a mode hm, vacuum_nonzero mode hm]

/-- Equal source memory, equal occurrence count and equal existing failure
status do NOT manufacture the participation contrast: the original future-use
test itself separates the two currently positive histories. -/
theorem trace_only_erasure_loses_actual_role_consequence (a : Parameters)
    (mode : 𝓢(Momentum, ℂ)) (hm : mode ≠ 0) :
    traceOnlyOutput a (keptHistory a mode) = traceOnlyOutput a (perturbedHistory a mode) ∧
    NativeUseGate a (keptHistory a mode) ∧ NativeUseGate a (perturbedHistory a mode) ∧
    NativeGuard a (keptHistory a mode) (perturbation mode) ∧
    ¬NativeGuard a (perturbedHistory a mode) (perturbation mode) := by
  refine ⟨?_, kept_native_gate a mode hm, actual_perturbed_native_gate a mode hm,
    kept_future_annihilation_guard a mode hm, actual_future_annihilation_guard_fails a mode hm⟩
  have hk := (kept_native_gate a mode hm).2
  have hp := (actual_perturbed_native_gate a mode hm).2
  simp only [traceOnlyOutput, hk, hp]
  rfl

theorem concrete_irreversible_active_participation :
    IrrevD SSMOriginalSourceConcretePreparedWitness.parameters ∧
    ActiveParticipation SSMOriginalSourceConcretePreparedWitness.parameters
      (initialHistory SSMOriginalSourceConcretePreparedWitness.parameters
        SSMOriginalSourceConcretePreparedWitness.mode)
      (perturbation SSMOriginalSourceConcretePreparedWitness.mode)
      (perturbation SSMOriginalSourceConcretePreparedWitness.mode) :=
  ⟨actual_irrevD _, actual_role_participation _ _
    SSMOriginalSourceConcretePreparedWitness.mode_nonzero⟩

end SSMOriginalReceivingPersistence
