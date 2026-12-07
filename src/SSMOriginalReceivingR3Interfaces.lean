import SSMOriginalReceivingWholeParticipation

/-! Source-forward structural interfaces on the actual retained grammar.
An interface is a successful literal append, and an active interface additionally
has an actual future-use contrast. Boundary co-reconstruction is proved by the
original-memory and ALL-context reindex equations; it is not a supplied field.
Finite paths compose only at the SAME intermediate history. All finite future
words remain questions, with no uniform length cap. This realizes the indicated
interface/path component of current R3 Definitions 3.5--3.12 and 9.1 on this
specified source. It does not identify a least original localization class or
establish that this grammar exhausts all physical RPI roles. Failed attempts
remain exact boundary diagnostics and are never active successful edges.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingR3Interfaces
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingWholeContexts SSMOriginalReceivingWholeRestoration
open SSMOriginalReceivingWholeParticipation

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

structure Interface (before after : MixedHistory a s Ω n I) where
  word : Word Ω n
  endpoint : after = appendHistory a s Ω n I before word
  positive : historyGate a s Ω n I after

theorem interface_source_positive {before after : MixedHistory a s Ω n I}
    (step : Interface a s Ω n I before after) : historyGate a s Ω n I before := by
  apply mixed_history_gate_is_prefix_closed a s Ω n I before step.word
  rw [← step.endpoint]
  exact step.positive

theorem actual_interface_identity_memory {before after : MixedHistory a s Ω n I}
    (step : Interface a s Ω n I before after) : after.original = before.original := by
  rw [step.endpoint]
  rfl

theorem actual_interface_all_context_square (law : LocalLaw.LocalLawParameters)
    {before after : MixedHistory a s Ω n I} (step : Interface a s Ω n I before after) :
    profile a s Ω n I law after = shiftProfile a s Ω n I step.word
      (profile a s Ω n I law before) := by
  exact (congrArg (profile a s Ω n I law) step.endpoint).trans
    (actual_profile_continuation a s Ω n I law before step.word)

theorem actual_interface_every_prefix_positive {before after : MixedHistory a s Ω n I}
    (step : Interface a s Ω n I before after) (initial suffix : Word Ω n)
    (decomposition : step.word = initial ++ suffix) :
    historyGate a s Ω n I (appendHistory a s Ω n I before initial) := by
  apply mixed_history_gate_is_prefix_closed a s Ω n I _ suffix
  have positive : historyGate a s Ω n I (appendHistory a s Ω n I before step.word) :=
    step.endpoint ▸ step.positive
  simpa only [append_assoc, ← decomposition] using positive

theorem actual_interface_joint_boundary (law : LocalLaw.LocalLawParameters)
    {before after : MixedHistory a s Ω n I} (step : Interface a s Ω n I before after) :
    after.original = before.original ∧
    profile a s Ω n I law after = shiftProfile a s Ω n I step.word
      (profile a s Ω n I law before) ∧
    historyFirstFailure a s Ω n I before = none ∧
    historyFirstFailure a s Ω n I after = none :=
  ⟨actual_interface_identity_memory a s Ω n I step,
    actual_interface_all_context_square a s Ω n I law step,
    (interface_source_positive a s Ω n I step).2, step.positive.2⟩

def EligibilityContrast (before after : MixedHistory a s Ω n I) : Prop :=
  ∃ probe : Word Ω n,
    ¬ (historyGate a s Ω n I (appendHistory a s Ω n I before probe) ↔
      historyGate a s Ω n I (appendHistory a s Ω n I after probe))

def ActiveInterface (before after : MixedHistory a s Ω n I) : Prop :=
  Nonempty (Interface a s Ω n I before after) ∧ EligibilityContrast a s Ω n I before after

theorem active_interface_is_actual_role_contrast (law : LocalLaw.LocalLawParameters)
    {before after : MixedHistory a s Ω n I}
    (active : ActiveInterface a s Ω n I before after) :
    profile a s Ω n I law before ≠ profile a s Ω n I law after := by
  intro same
  obtain ⟨probe, different⟩ := active.2
  apply different
  exact Iff.of_eq (congrArg (fun p : ContextProfile a s Ω n I => p.qualification probe) same)

inductive Path : MixedHistory a s Ω n I → MixedHistory a s Ω n I → Prop
  | refl (history) (positive : historyGate a s Ω n I history) : Path history history
  | snoc {first middle last} : Path first middle →
      ActiveInterface a s Ω n I middle last → Path first last

theorem path_target_positive {first last : MixedHistory a s Ω n I}
    (path : Path a s Ω n I first last) : historyGate a s Ω n I last := by
  cases path with
  | refl positive => exact positive
  | snoc _ active => obtain ⟨step⟩ := active.1; exact step.positive

theorem path_has_actual_word {first last : MixedHistory a s Ω n I}
    (path : Path a s Ω n I first last) :
    ∃ word : Word Ω n, last = appendHistory a s Ω n I first word := by
  induction path with
  | refl _ => exact ⟨[], (append_nil a s Ω n I first).symm⟩
  | snoc earlier active ih =>
      obtain ⟨word, same⟩ := ih
      obtain ⟨step⟩ := active.1
      exact ⟨word ++ step.word, step.endpoint.trans
        ((congrArg (fun h => appendHistory a s Ω n I h step.word) same).trans
          (append_assoc a s Ω n I first word step.word))⟩

theorem path_composition {first middle last : MixedHistory a s Ω n I}
    (one : Path a s Ω n I first middle) (two : Path a s Ω n I middle last) :
    Path a s Ω n I first last := by
  induction two with
  | refl _ => exact one
  | snoc earlier active ih => exact Path.snoc ih active

theorem actual_path_joint_boundary (law : LocalLaw.LocalLawParameters)
    {first last : MixedHistory a s Ω n I} (path : Path a s Ω n I first last) :
    ∃ step : Interface a s Ω n I first last,
      last.original = first.original ∧
      profile a s Ω n I law last = shiftProfile a s Ω n I step.word
        (profile a s Ω n I law first) := by
  obtain ⟨word, same⟩ := path_has_actual_word a s Ω n I path
  let step : Interface a s Ω n I first last := ⟨word, same, path_target_positive a s Ω n I path⟩
  exact ⟨step, actual_interface_identity_memory a s Ω n I step,
    actual_interface_all_context_square a s Ω n I law step⟩

def localContinuationDomain (first : MixedHistory a s Ω n I) : Set (MixedHistory a s Ω n I) :=
  {last | Path a s Ω n I first last}

theorem actual_local_domain_closed_under_matched_composition
    {first middle last : MixedHistory a s Ω n I}
    (one : middle ∈ localContinuationDomain a s Ω n I first)
    (two : last ∈ localContinuationDomain a s Ω n I middle) :
    last ∈ localContinuationDomain a s Ω n I first := path_composition a s Ω n I one two

theorem actual_perturbation_active_interface (Y : ChargedSM.YukawaParameters I) :
    ActiveInterface a s Ω n I (preparedMixedHistory a s Ω n I Y) (disturbedHistory a s Ω n I Y) := by
  refine ⟨⟨⟨disturbanceWord Ω n, rfl, disturbed_history_gate a s Ω n I Y⟩⟩, ?_⟩
  refine ⟨disturbanceWord Ω n, ?_⟩
  intro same
  have contrast := actual_whole_positive_role_contrast a s Ω n I Y
  apply contrast.2.2.2
  apply (actual_qualification_iff a s Ω n I _ _).mpr
  exact same.mp ((actual_qualification_iff a s Ω n I _ _).mp contrast.2.2.1)

theorem actual_nontrivial_local_domain (law : LocalLaw.LocalLawParameters)
    (Y : ChargedSM.YukawaParameters I) :
    disturbedHistory a s Ω n I Y ∈ localContinuationDomain a s Ω n I
      (preparedMixedHistory a s Ω n I Y) ∧
    profile a s Ω n I law (preparedMixedHistory a s Ω n I Y) ≠
      profile a s Ω n I law (disturbedHistory a s Ω n I Y) := by
  have active := actual_perturbation_active_interface a s Ω n I Y
  exact ⟨Path.snoc (Path.refl _ (prepared_mixed_history_gate a s Ω n I Y)) active,
    active_interface_is_actual_role_contrast a s Ω n I law active⟩

theorem no_active_interface_repairs_original_failure {before after : MixedHistory a s Ω n I}
    (index : Nat) (failed : historyFirstFailure a s Ω n I before = some index) :
    ¬ ActiveInterface a s Ω n I before after := by
  intro active
  obtain ⟨step⟩ := active.1
  have denied := (mixed_original_failure_never_repaired a s Ω n I before index failed step.word).2
  exact denied (step.endpoint ▸ step.positive)

end SSMOriginalReceivingR3Interfaces
