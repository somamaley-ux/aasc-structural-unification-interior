import SSMActualSourceWeakCP

/-! Actual finite partial continuation on the SAME charged/neutral source.
The native operation graphs, exact raw/old domains and first failures are
received without a completed physical continuation or boundary certificate.
These are the declared native interfaces, not a new terminal boundary state. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.ActualLawReception
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket RetainedSource
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def runNeutralWord : List (SourceOperation Ω n) → NeutralSource a s Ω n I →
    Option (NeutralSource a s Ω n I)
  | [],x => some x
  | op::rest,x => (neutralExecute a s Ω n I op x).bind (runNeutralWord rest)

def firstNeutralFailure : List (SourceOperation Ω n) → NeutralSource a s Ω n I → Option Nat
  | [],_ => none
  | op::rest,x => match neutralExecute a s Ω n I op x with
    | none => some 0
    | some y => (firstNeutralFailure rest y).map Nat.succ

theorem actual_neutral_word_raw_square (word : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) :
    (runNeutralWord a s Ω n I word x).map (neutralToRaw a s Ω n I) =
      runWord a s Ω n I word (neutralToRaw a s Ω n I x) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      have square := neutral_operation_exact_raw_square a s Ω n I op x
      cases h : neutralExecute a s Ω n I op x with
      | none =>
          simp only [h,Option.map_none] at square
          simp [runNeutralWord,runWord,h,← square]
      | some y =>
          simp only [h,Option.map_some] at square
          simpa only [runNeutralWord,runWord,h,← square,Option.bind_some] using ih y

theorem actual_neutral_first_failure_raw_exact (word : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) :
    firstNeutralFailure a s Ω n I word x =
      sourceFirstFailure a s Ω n I word (neutralToRaw a s Ω n I x) := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      have square := neutral_operation_exact_raw_square a s Ω n I op x
      cases h : neutralExecute a s Ω n I op x with
      | none =>
          simp only [h,Option.map_none] at square
          simp [firstNeutralFailure,sourceFirstFailure,h,← square]
      | some y =>
          simp only [h,Option.map_some] at square
          simp only [firstNeutralFailure,sourceFirstFailure,h,← square]
          exact congrArg (Option.map Nat.succ) (ih y)

theorem actual_neutral_word_composition (left right : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) :
    runNeutralWord a s Ω n I (left++right) x =
      (runNeutralWord a s Ω n I left x).bind (runNeutralWord a s Ω n I right) := by
  induction left generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append,runNeutralWord]
      cases h : neutralExecute a s Ω n I op x with
      | none => rfl
      | some y => exact ih y

def NativeSourceContinuation (x y : NeutralSource a s Ω n I) : Prop :=
  ∃ word,runNeutralWord a s Ω n I word x=some y

theorem native_source_continuation_refl (x : NeutralSource a s Ω n I) :
    NativeSourceContinuation a s Ω n I x x := ⟨[],rfl⟩

theorem native_source_continuation_trans (x y z : NeutralSource a s Ω n I)
    (first : NativeSourceContinuation a s Ω n I x y)
    (second : NativeSourceContinuation a s Ω n I y z) :
    NativeSourceContinuation a s Ω n I x z := by
  obtain ⟨left,hl⟩ := first
  obtain ⟨right,hr⟩ := second
  refine ⟨left++right,?_⟩
  rw [actual_neutral_word_composition,hl]
  exact hr

theorem actual_neutral_word_preserves_gate (word : List (SourceOperation Ω n))
    (x y : NeutralSource a s Ω n I) (gate : neutralSourceGate a s Ω n I x)
    (success : runNeutralWord a s Ω n I word x=some y) : neutralSourceGate a s Ω n I y := by
  have square := actual_neutral_word_raw_square a s Ω n I word x
  rw [success,Option.map_some] at square
  exact run_word_preserves_source_gate a s Ω n I word _ _ gate square.symm

theorem neutral_no_failure_iff_actual_endpoint (word : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) :
    firstNeutralFailure a s Ω n I word x=none ↔
      ∃ y,runNeutralWord a s Ω n I word x=some y := by
  induction word generalizing x with
  | nil => simp [firstNeutralFailure,runNeutralWord]
  | cons op rest ih =>
      cases h : neutralExecute a s Ω n I op x with
      | none => simp [firstNeutralFailure,runNeutralWord,h]
      | some y => simpa [firstNeutralFailure,runNeutralWord,h] using ih y

theorem actual_neutral_first_failure_append_retained (left right : List (SourceOperation Ω n))
    (x : NeutralSource a s Ω n I) (index : Nat)
    (failed : firstNeutralFailure a s Ω n I left x=some index) :
    firstNeutralFailure a s Ω n I (left++right) x=some index := by
  rw [actual_neutral_first_failure_raw_exact] at failed ⊢
  exact first_failure_append_retained a s Ω n I left right _ index failed

theorem actual_neutral_old_first_failure_exact (word : List (NetworkOperation n))
    (x : NeutralSource a s Ω n I) :
    firstNeutralFailure a s Ω n I (word.map SourceOperation.old) x =
      networkFirstFailure a s Ω n word x.old := by
  rw [actual_neutral_first_failure_raw_exact,all_old_operations_retain_exact_first_failure]
  rfl

structure NativeLawHistory where
  original : NeutralSource a s Ω n I
  program : List (SourceOperation Ω n)

def appendNativeLawHistory (h : NativeLawHistory a s Ω n I) (extra : List (SourceOperation Ω n)) :
    NativeLawHistory a s Ω n I := ⟨h.original,h.program++extra⟩

def nativeLawHistoryGate (h : NativeLawHistory a s Ω n I) : Prop :=
  neutralSourceGate a s Ω n I h.original ∧ firstNeutralFailure a s Ω n I h.program h.original=none

theorem native_law_history_has_actual_endpoint (h : NativeLawHistory a s Ω n I)
    (admitted : nativeLawHistoryGate a s Ω n I h) :
    ∃ y,runNeutralWord a s Ω n I h.program h.original=some y ∧ neutralSourceGate a s Ω n I y := by
  obtain ⟨y,hy⟩ := (neutral_no_failure_iff_actual_endpoint a s Ω n I _ _).mp admitted.2
  exact ⟨y,hy,actual_neutral_word_preserves_gate a s Ω n I _ _ _ admitted.1 hy⟩

theorem native_law_history_first_failure_not_repaired (h : NativeLawHistory a s Ω n I)
    (index : Nat) (failed : firstNeutralFailure a s Ω n I h.program h.original=some index)
    (extra : List (SourceOperation Ω n)) :
    firstNeutralFailure a s Ω n I (appendNativeLawHistory a s Ω n I h extra).program h.original=some index ∧
      ¬nativeLawHistoryGate a s Ω n I (appendNativeLawHistory a s Ω n I h extra) := by
  have retained := actual_neutral_first_failure_append_retained a s Ω n I _ extra _ index failed
  refine ⟨retained,?_⟩
  intro admitted
  have noFailure := admitted.2
  change firstNeutralFailure a s Ω n I (h.program++extra) h.original=none at noFailure
  rw [noFailure] at retained
  simp at retained

theorem actual_neutral_word_retains_same_family_use (law : LocalLaw.LocalLawParameters)
    (word : List (SourceOperation Ω n)) (x y : NeutralSource a s Ω n I)
    (success : runNeutralWord a s Ω n I word x=some y) (e : OriginalFamilyUse I) :
    sourceFamilyUse a s Ω n I law y e=sourceFamilyUse a s Ω n I law x e := by
  induction word generalizing x with
  | nil => cases success; rfl
  | cons op rest ih =>
      cases h : neutralExecute a s Ω n I op x with
      | none => simp [runNeutralWord,h] at success
      | some z =>
          have tail : runNeutralWord a s Ω n I rest z=some y := by
            simpa [runNeutralWord,h] using success
          exact (ih z tail).trans
            (all_apparatus_operations_retain_same_family_use a s Ω n I law op x z h e)

end AASCKleinGordon.StructuralSM.ActualLawReception
