import SSMRetainedRawDiagramSource
import OSRNetworkEvolution

/-! Actual mixed performance histories. The initial raw source and executed
word are retained; no outcome or standing certificate is a constructor field.
First failure includes old apparatus and metric requests as well as native
preparation uses. Raw current-state soundness is not claimed irreversible:
the history gate checks the original input and the complete failed-prefix log.
-/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing.SRIntegration AASCKleinGordon.OperationalSR

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

def runWord : List (SourceOperation Ω n) → RawDiagramSource a s Ω n I →
    Option (RawDiagramSource a s Ω n I)
  | [],x => some x
  | operation::rest,x => (execute a s Ω n I operation x).bind (runWord rest)

def sourceFirstFailure : List (SourceOperation Ω n) → RawDiagramSource a s Ω n I → Option Nat
  | [],_ => none
  | operation::rest,x => match execute a s Ω n I operation x with
      | none => some 0
      | some y => (sourceFirstFailure rest y).map Nat.succ

theorem run_word_append (first second : List (SourceOperation Ω n))
    (x : RawDiagramSource a s Ω n I) :
    runWord a s Ω n I (first ++ second) x =
      (runWord a s Ω n I first x).bind (runWord a s Ω n I second) := by
  induction first generalizing x with
  | nil => rfl
  | cons operation rest ih =>
      simp only [List.cons_append,runWord]
      cases h : execute a s Ω n I operation x with
      | none => rfl
      | some y => exact ih y

theorem run_none_append (first second : List (SourceOperation Ω n))
    (x : RawDiagramSource a s Ω n I) (failed : runWord a s Ω n I first x = none) :
    runWord a s Ω n I (first ++ second) x = none := by
  rw [run_word_append,failed]
  rfl

theorem no_failure_iff_run_some (word : List (SourceOperation Ω n))
    (x : RawDiagramSource a s Ω n I) :
    sourceFirstFailure a s Ω n I word x = none ↔
      ∃ y, runWord a s Ω n I word x = some y := by
  induction word generalizing x with
  | nil => simp [sourceFirstFailure,runWord]
  | cons operation rest ih =>
      cases h : execute a s Ω n I operation x with
      | none => simp [sourceFirstFailure,runWord,h]
      | some y => simpa [sourceFirstFailure,runWord,h] using ih y

theorem first_failure_append_retained (first second : List (SourceOperation Ω n))
    (x : RawDiagramSource a s Ω n I) (index : Nat)
    (failed : sourceFirstFailure a s Ω n I first x = some index) :
    sourceFirstFailure a s Ω n I (first ++ second) x = some index := by
  induction first generalizing x index with
  | nil => simp [sourceFirstFailure] at failed
  | cons operation rest ih =>
      cases h : execute a s Ω n I operation x with
      | none =>
          simpa [sourceFirstFailure,h] using failed
      | some y =>
          cases hf : sourceFirstFailure a s Ω n I rest y with
          | none => simp [sourceFirstFailure,h,hf] at failed
          | some k =>
              have next := ih y k hf
              simpa [sourceFirstFailure,h,hf,next] using failed

theorem no_failure_append_prefix (first second : List (SourceOperation Ω n))
    (x : RawDiagramSource a s Ω n I)
    (admitted : sourceFirstFailure a s Ω n I (first ++ second) x = none) :
    sourceFirstFailure a s Ω n I first x = none := by
  cases h : sourceFirstFailure a s Ω n I first x with
  | none => rfl
  | some index =>
      have retained := first_failure_append_retained a s Ω n I first second x index h
      rw [admitted] at retained
      simp at retained

theorem run_word_preserves_source_gate (word : List (SourceOperation Ω n))
    (x y : RawDiagramSource a s Ω n I) (positive : sourceGate a s Ω n I x)
    (success : runWord a s Ω n I word x = some y) : sourceGate a s Ω n I y := by
  induction word generalizing x with
  | nil => cases success; exact positive
  | cons operation rest ih =>
      cases h : execute a s Ω n I operation x with
      | none => simp [runWord,h] at success
      | some z =>
          apply ih z (operation_preserves_source_gate a s Ω n I operation x z positive h)
          simpa [runWord,h] using success

structure MixedHistory where
  original : RawDiagramSource a s Ω n I
  program : List (SourceOperation Ω n)

def appendHistory (history : MixedHistory a s Ω n I) (extra : List (SourceOperation Ω n)) :
    MixedHistory a s Ω n I := ⟨history.original,history.program ++ extra⟩

def historyGate (history : MixedHistory a s Ω n I) : Prop :=
  sourceGate a s Ω n I history.original ∧
    sourceFirstFailure a s Ω n I history.program history.original = none

def historyFirstFailure (history : MixedHistory a s Ω n I) : Option Nat :=
  sourceFirstFailure a s Ω n I history.program history.original

theorem append_history_original_retained (history : MixedHistory a s Ω n I)
    (extra : List (SourceOperation Ω n)) :
    (appendHistory a s Ω n I history extra).original = history.original := rfl

theorem admitted_mixed_history_has_actual_endpoint (history : MixedHistory a s Ω n I)
    (positive : historyGate a s Ω n I history) :
    ∃ y, runWord a s Ω n I history.program history.original = some y ∧
      sourceGate a s Ω n I y := by
  obtain ⟨y,success⟩ := (no_failure_iff_run_some a s Ω n I _ _).mp positive.2
  exact ⟨y,success,run_word_preserves_source_gate a s Ω n I _ _ _ positive.1 success⟩

theorem mixed_history_gate_is_prefix_closed (history : MixedHistory a s Ω n I)
    (extra : List (SourceOperation Ω n))
    (positive : historyGate a s Ω n I (appendHistory a s Ω n I history extra)) :
    historyGate a s Ω n I history :=
  ⟨positive.1,no_failure_append_prefix a s Ω n I _ _ _ positive.2⟩

theorem mixed_original_failure_never_repaired (history : MixedHistory a s Ω n I)
    (index : Nat) (failed : historyFirstFailure a s Ω n I history = some index)
    (extra : List (SourceOperation Ω n)) :
    historyFirstFailure a s Ω n I (appendHistory a s Ω n I history extra) = some index ∧
      ¬historyGate a s Ω n I (appendHistory a s Ω n I history extra) := by
  have retained := first_failure_append_retained a s Ω n I history.program extra
    history.original index failed
  refine ⟨retained,?_⟩
  intro positive
  have noFailure := positive.2
  change sourceFirstFailure a s Ω n I (history.program ++ extra) history.original = none at noFailure
  rw [noFailure] at retained
  simp at retained

theorem all_old_operations_retain_exact_first_failure (operations : List (NetworkOperation n))
    (x : RawDiagramSource a s Ω n I) :
    sourceFirstFailure a s Ω n I (operations.map SourceOperation.old) x =
      networkFirstFailure a s Ω n operations x.old := by
  induction operations generalizing x with
  | nil => rfl
  | cons operation rest ih =>
      cases h : networkOperation a s Ω n operation x.old with
      | none => simp [sourceFirstFailure,networkFirstFailure,execute,h]
      | some y => simpa [sourceFirstFailure,networkFirstFailure,execute,h] using
          congrArg (Option.map Nat.succ) (ih {x with old := y})

end AASCKleinGordon.StructuralSM.RetainedSource
