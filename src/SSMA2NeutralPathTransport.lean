import SSMRetainedNeutralReceiverAction
import SSMRetainedMixedHistories

/-! Actual finite neutral-source transport before any A2 role certificate.
Every old/native/metric operation and its Option failure is retained. The
source runner, the full neutral receiver and the lower original raw receiver
are independently evaluated and then proved to commute. Endpoint basis
covariance is derived from the actual source operation square. These maps do
not identify a continuation word with a gauge arrow or infer original R3--R5
admission from a matrix action. The original Omega is unchanged throughout.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceForwardTransport
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.OperationalSR GenerationPacket SourceQualified.Stabilizer
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def sourceRun : List (SourceOperation Ω n) → NeutralSource a s Ω n I →
    Option (NeutralSource a s Ω n I)
  | [], x => some x
  | operation :: rest, x => (neutralExecute a s Ω n I operation x).bind (sourceRun rest)

theorem source_run_append (first second : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) :
    sourceRun a s Ω n I (first ++ second) x =
      (sourceRun a s Ω n I first x).bind (sourceRun a s Ω n I second) := by
  induction first generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, sourceRun]
      cases actual : neutralExecute a s Ω n I op x with
      | none => rfl
      | some y => exact ih y

theorem source_run_raw_square (word : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) :
    (sourceRun a s Ω n I word x).map (neutralToRaw a s Ω n I) =
      runWord a s Ω n I word (neutralToRaw a s Ω n I x) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      have square := neutral_operation_exact_raw_square a s Ω n I op x
      cases actual : neutralExecute a s Ω n I op x with
      | none =>
          rw [actual, Option.map_none] at square
          simp only [sourceRun, actual, Option.bind_none, Option.map_none, runWord, ← square]
      | some y =>
          rw [actual, Option.map_some] at square
          simp only [sourceRun, actual, Option.bind_some, runWord, ← square]
          exact ih y

theorem source_run_preserves_gate (word : List (SourceOperation Ω n))
    (x y : NeutralSource a s Ω n I) (positive : neutralSourceGate a s Ω n I x)
    (actual : sourceRun a s Ω n I word x = some y) : neutralSourceGate a s Ω n I y := by
  induction word generalizing x with
  | nil => cases actual; exact positive
  | cons op rest ih =>
      cases step : neutralExecute a s Ω n I op x with
      | none => simp [sourceRun, step] at actual
      | some z =>
          apply ih z (neutral_operation_preserves_source_gate a s Ω n I op x z positive step)
          simpa only [sourceRun, step, Option.bind_some] using actual

theorem source_run_retains_family_use (law : LocalLaw.LocalLawParameters)
    (word : List (SourceOperation Ω n)) (x y : NeutralSource a s Ω n I)
    (actual : sourceRun a s Ω n I word x = some y) (expression : OriginalFamilyUse I) :
    sourceFamilyUse a s Ω n I law y expression = sourceFamilyUse a s Ω n I law x expression := by
  induction word generalizing x with
  | nil => cases actual; rfl
  | cons op rest ih =>
      cases step : neutralExecute a s Ω n I op x with
      | none => simp [sourceRun, step] at actual
      | some z =>
          have continued : sourceRun a s Ω n I rest z = some y := by
            simpa only [sourceRun, step, Option.bind_some] using actual
          exact (ih z continued).trans
            (all_apparatus_operations_retain_same_family_use a s Ω n I law op x z step expression)

def receiverRun (law : LocalLaw.LocalLawParameters) : List (SourceOperation Ω n) →
    NeutralReceiver a s Ω n I law → Option (NeutralReceiver a s Ω n I law)
  | [], r => some r
  | operation :: rest, r =>
      (neutralReceiverOperation a s Ω n I law operation r).bind (receiverRun law rest)

theorem receiver_run_source_square (law : LocalLaw.LocalLawParameters)
    (word : List (SourceOperation Ω n)) (x : NeutralSource a s Ω n I) :
    receiverRun a s Ω n I law word (neutralPresent a s Ω n I law x) =
      (sourceRun a s Ω n I word x).map (neutralPresent a s Ω n I law) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [receiverRun, neutral_receiver_operation_square, sourceRun]
      cases step : neutralExecute a s Ω n I op x with
      | none => rfl
      | some y => exact ih y

theorem receiver_run_domain_exact (law : LocalLaw.LocalLawParameters)
    (word : List (SourceOperation Ω n)) (x : NeutralSource a s Ω n I) :
    (receiverRun a s Ω n I law word (neutralPresent a s Ω n I law x)).isSome =
      (sourceRun a s Ω n I word x).isSome := by
  rw [receiver_run_source_square, Option.isSome_map]

theorem receiver_run_lower_ledger_square (law : LocalLaw.LocalLawParameters)
    (word : List (SourceOperation Ω n)) (x : NeutralSource a s Ω n I) :
    (receiverRun a s Ω n I law word (neutralPresent a s Ω n I law x)).map
        (receiverRaw a s Ω n I law) =
      (runWord a s Ω n I word (neutralToRaw a s Ω n I x)).map (present a s Ω n I law) := by
  rw [receiver_run_source_square, Option.map_map]
  have square := congrArg (Option.map (present a s Ω n I law))
    (source_run_raw_square a s Ω n I word x)
  simpa only [Option.map_map, Function.comp_def, actual_neutral_raw_receiver_square] using square

theorem source_run_basis_square (g : FiveUnitaryCoefficientGroup I)
    (word : List (SourceOperation Ω n)) (x : NeutralSource a s Ω n I) :
    sourceRun a s Ω n I word (changeNeutralBasis a s Ω n I g x) =
      (sourceRun a s Ω n I word x).map (changeNeutralBasis a s Ω n I g) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [sourceRun, actual_changed_source_operation_square]
      cases step : neutralExecute a s Ω n I op x with
      | none => rfl
      | some y => exact ih y

theorem source_run_basis_failure_exact (g : FiveUnitaryCoefficientGroup I)
    (word : List (SourceOperation Ω n)) (x : NeutralSource a s Ω n I) :
    sourceRun a s Ω n I word (changeNeutralBasis a s Ω n I g x) = none ↔
      sourceRun a s Ω n I word x = none := by
  rw [source_run_basis_square]
  cases sourceRun a s Ω n I word x <;> simp

theorem source_run_failure_permanent (first second : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) (failed : sourceRun a s Ω n I first x = none) :
    sourceRun a s Ω n I (first ++ second) x = none := by
  rw [source_run_append, failed]
  rfl

end AASCKleinGordon.StructuralSM.SourceForwardTransport
