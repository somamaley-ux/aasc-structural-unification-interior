import SSMRetainedNeutralReceiver
import SSMRetainedMixedHistories

/-! Literal enriched neutral execution histories. Raw-port agreement is a
proved execution/failure square, not an automatic lift of raw licensing.
Original phases, linked basis and positive mass scale remain in the source.
The actual extra neutral readers are received by the following task module. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingNeutralHistories
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open GenerationPacket

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def neutralRun : List (SourceOperation Ω n) → NeutralSource a s Ω n I →
    Option (NeutralSource a s Ω n I)
  | [], source => some source
  | operation :: rest, source => (neutralExecute a s Ω n I operation source).bind (neutralRun rest)

def neutralFirstFailure : List (SourceOperation Ω n) → NeutralSource a s Ω n I → Option Nat
  | [], _ => none
  | operation :: rest, source => match neutralExecute a s Ω n I operation source with
    | none => some 0
    | some next => (neutralFirstFailure rest next).map Nat.succ

theorem actual_neutral_word_raw_square (word : List (SourceOperation Ω n))
    (source : NeutralSource a s Ω n I) :
    (neutralRun a s Ω n I word source).map (neutralToRaw a s Ω n I) =
      runWord a s Ω n I word (neutralToRaw a s Ω n I source) := by
  induction word generalizing source with
  | nil => rfl
  | cons operation rest ih =>
    have step := neutral_operation_exact_raw_square a s Ω n I operation source
    cases actual : neutralExecute a s Ω n I operation source with
    | none =>
      simp only [actual, Option.map_none] at step
      simp [neutralRun, actual, runWord, ← step]
    | some next =>
      simp only [actual, Option.map_some] at step
      simpa only [neutralRun, actual, Option.bind_some, runWord, ← step] using ih next

theorem actual_neutral_first_failure_raw_square (word : List (SourceOperation Ω n))
    (source : NeutralSource a s Ω n I) :
    neutralFirstFailure a s Ω n I word source =
      sourceFirstFailure a s Ω n I word (neutralToRaw a s Ω n I source) := by
  induction word generalizing source with
  | nil => rfl
  | cons operation rest ih =>
    have step := neutral_operation_exact_raw_square a s Ω n I operation source
    cases actual : neutralExecute a s Ω n I operation source with
    | none =>
      simp only [actual, Option.map_none] at step
      simp [neutralFirstFailure, actual, sourceFirstFailure, ← step]
    | some next =>
      simp only [actual, Option.map_some] at step
      simpa only [neutralFirstFailure, actual, sourceFirstFailure, ← step] using
        congrArg (Option.map Nat.succ) (ih next)

theorem neutral_no_failure_iff_actual_endpoint (word : List (SourceOperation Ω n))
    (source : NeutralSource a s Ω n I) :
    neutralFirstFailure a s Ω n I word source = none ↔
      ∃ endpoint, neutralRun a s Ω n I word source = some endpoint := by
  induction word generalizing source with
  | nil => simp [neutralFirstFailure, neutralRun]
  | cons operation rest ih =>
    cases actual : neutralExecute a s Ω n I operation source with
    | none => simp [neutralFirstFailure, neutralRun, actual]
    | some next => simpa [neutralFirstFailure, neutralRun, actual] using ih next

structure NeutralHistory where
  original : NeutralSource a s Ω n I
  program : List (SourceOperation Ω n)

def append (history : NeutralHistory a s Ω n I) (word : List (SourceOperation Ω n)) :
    NeutralHistory a s Ω n I := ⟨history.original, history.program ++ word⟩

def forgetHistory (history : NeutralHistory a s Ω n I) : MixedHistory a s Ω n I :=
  ⟨neutralToRaw a s Ω n I history.original, history.program⟩

def enrichedGate (history : NeutralHistory a s Ω n I) : Prop :=
  neutralSourceGate a s Ω n I history.original ∧
    neutralFirstFailure a s Ω n I history.program history.original = none

def enrichedFirstFailure (history : NeutralHistory a s Ω n I) : Option Nat :=
  neutralFirstFailure a s Ω n I history.program history.original

theorem original_neutral_memory_retained (history : NeutralHistory a s Ω n I)
    (word : List (SourceOperation Ω n)) : (append a s Ω n I history word).original = history.original := rfl

theorem actual_history_gate_raw_square (history : NeutralHistory a s Ω n I) :
    enrichedGate a s Ω n I history ↔ historyGate a s Ω n I (forgetHistory a s Ω n I history) := by
  unfold enrichedGate historyGate forgetHistory neutralSourceGate
  rw [actual_neutral_first_failure_raw_square]

theorem actual_history_failure_raw_square (history : NeutralHistory a s Ω n I) :
    enrichedFirstFailure a s Ω n I history =
      historyFirstFailure a s Ω n I (forgetHistory a s Ω n I history) :=
  actual_neutral_first_failure_raw_square a s Ω n I _ _

theorem actual_enriched_failure_never_repaired (history : NeutralHistory a s Ω n I)
    (index : Nat) (failed : enrichedFirstFailure a s Ω n I history = some index)
    (word : List (SourceOperation Ω n)) :
    enrichedFirstFailure a s Ω n I (append a s Ω n I history word) = some index ∧
      ¬enrichedGate a s Ω n I (append a s Ω n I history word) := by
  rw [actual_history_failure_raw_square] at failed
  have retained := mixed_original_failure_never_repaired a s Ω n I _ index failed word
  constructor
  · rw [actual_history_failure_raw_square]
    exact retained.1
  · intro positive
    exact retained.2 ((actual_history_gate_raw_square a s Ω n I _).mp positive)

def preparedEnrichedHistory (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {μ : ℝ // 0 < μ}) : NeutralHistory a s Ω n I :=
  ⟨preparedNeutralSource a s Ω n I z F μ, []⟩

theorem actual_prepared_enriched_gate (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {μ : ℝ // 0 < μ}) : enrichedGate a s Ω n I (preparedEnrichedHistory a s Ω n I z F μ) :=
  ⟨prepared_neutral_source_gate a s Ω n I z F μ, rfl⟩

end SSMOriginalReceivingNeutralHistories
