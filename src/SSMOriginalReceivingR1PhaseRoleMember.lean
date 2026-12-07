import SSMOriginalReceivingRetainedPhaseInterpreter
import SSMOriginalReceivingPhaseChartReception
import SSMOriginalReceivingR1PublicRoleMember

/-! Physical R1 Def4.3, DOI20119796 PDF11: actual standing/failure output
role on the EXISTING enriched 069 regime, received from the original mixed
source by the preceding interpreter. All future original and phase questions
are retained. The same-D fixed original, actual supported distinctions,
continuation congruence, reversible coordinate readout and exact no-repair
properties are conclusions, not input SourceInternal/preservation fields.
This establishes that specified sufficient output role; the wider original
physical LCD/carrier/particle/transport probe interpretation is still explicit.
It does not identify this role alone with all physical FD or all A4 probes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR1PhaseRoleMember
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource gate)
open SSMOriginalReceivingWeylPartialPhaseUse (Operation firstFailure)
open SSMOriginalReceivingPhaseHistories (History historyGate append)
open AASC.KernelReference
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)
abbrev Program := List (Operation a Ω n)
inductive Question where
  | qualification (future : Program a Ω n)
  | failure (future : Program a Ω n) (claimed : Option Nat)
abbrev Output := Question a Ω n → Bool

def reader (x : RawSource a s Ω n (FockHilbert a) M) (program : Program a Ω n) : Output a Ω n
  | .qualification future => decide (historyGate a s Ω n M ⟨x,program ++ future⟩)
  | .failure future claimed => decide (firstFailure a s Ω n M (program ++ future) x = claimed)

def standing (x : RawSource a s Ω n (FockHilbert a) M) (program future : Program a Ω n) : Prop :=
  (ObjecthoodNecessity.canonicalRegime (SSMOriginalReceivingPhaseHistories.useIncidence a s Ω n M)).Standing
    ((⟨x,program⟩ : History a s Ω n M),future)

theorem actual_qualification_is_public_standing
    (x : RawSource a s Ω n (FockHilbert a) M) (program future : Program a Ω n) :
    reader a s Ω n M x program (.qualification future) = true ↔ standing a s Ω n M x program future := by
  rw [standing,SSMOriginalReceivingPhaseHistories.actual_public_standing_iff]
  change decide (historyGate a s Ω n M ⟨x,program ++ future⟩) = true ↔
    historyGate a s Ω n M ⟨x,program ++ future⟩
  simp only [decide_eq_true_eq]

theorem actual_failure_question_is_original_occurrence
    (x : RawSource a s Ω n (FockHilbert a) M) (program future : Program a Ω n) (claimed : Option Nat) :
    reader a s Ω n M x program (.failure future claimed) = true ↔
      firstFailure a s Ω n M (program ++ future) x = claimed := by
  simp only [reader,decide_eq_true_eq]

def RoleContrast (x : RawSource a s Ω n (FockHilbert a) M) (one two : Program a Ω n) : Prop :=
  (∃ future, ¬(standing a s Ω n M x one future ↔ standing a s Ω n M x two future)) ∨
  (∃ future, firstFailure a s Ω n M (one ++ future) x ≠ firstFailure a s Ω n M (two ++ future) x)

theorem actual_every_output_distinction_has_original_role_witness
    (x : RawSource a s Ω n (FockHilbert a) M) (one two : Program a Ω n) :
    reader a s Ω n M x one ≠ reader a s Ω n M x two ↔ RoleContrast a s Ω n M x one two := by
  constructor
  · intro different
    by_contra absent
    apply different
    funext question
    cases question with
    | qualification future =>
        apply Bool.eq_iff_iff.mpr
        rw [actual_qualification_is_public_standing,actual_qualification_is_public_standing]
        by_contra contrast
        exact absent (Or.inl ⟨future,contrast⟩)
    | failure future claimed =>
        have same : firstFailure a s Ω n M (one ++ future) x =
            firstFailure a s Ω n M (two ++ future) x := by
          by_contra contrast
          exact absent (Or.inr ⟨future,contrast⟩)
        simp [reader,same]
  · intro contrast same
    rcases contrast with ⟨future,different⟩ | ⟨future,different⟩
    · apply different
      rw [←actual_qualification_is_public_standing,←actual_qualification_is_public_standing,same]
    · have atClaim := congrFun same (.failure future (firstFailure a s Ω n M (one ++ future) x))
      have good := (actual_failure_question_is_original_occurrence a s Ω n M x one future _).mpr rfl
      have other := (actual_failure_question_is_original_occurrence a s Ω n M x two future _).mp
        (atClaim.symm.trans good)
      exact different other.symm

def shift (word : Program a Ω n) : Question a Ω n → Question a Ω n
  | .qualification future => .qualification (word ++ future)
  | .failure future claimed => .failure (word ++ future) claimed

def continueOutput (word : Program a Ω n) (output : Output a Ω n) : Output a Ω n :=
  fun question => output (shift a Ω n word question)

theorem actual_output_action_identity (output : Output a Ω n) : continueOutput a Ω n [] output = output := by
  funext question
  cases question <;> rfl

theorem actual_output_action_composition (first second : Program a Ω n) (output : Output a Ω n) :
    continueOutput a Ω n second (continueOutput a Ω n first output) =
      continueOutput a Ω n (first ++ second) output := by
  funext question
  cases question <;> simp [continueOutput,shift,List.append_assoc]

theorem actual_reader_continuation (x : RawSource a s Ω n (FockHilbert a) M)
    (program extra : Program a Ω n) : reader a s Ω n M x (program ++ extra) =
      continueOutput a Ω n extra (reader a s Ω n M x program) := by
  funext question
  cases question <;> simp [reader,continueOutput,shift,List.append_assoc]

theorem actual_fibre_continuation_congruence (x : RawSource a s Ω n (FockHilbert a) M)
    (one two extra : Program a Ω n) (same : reader a s Ω n M x one = reader a s Ω n M x two) :
    reader a s Ω n M x (one ++ extra) = reader a s Ω n M x (two ++ extra) := by
  rw [actual_reader_continuation,actual_reader_continuation,same]

def chartQuestion (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a) : Question a Ω n → Question a Ω n
  | .qualification future => .qualification (future.map (SSMOriginalReceivingPhaseChartReception.operation a Ω n E))
  | .failure future claimed => .failure (future.map (SSMOriginalReceivingPhaseChartReception.operation a Ω n E)) claimed

theorem actual_skin_and_role_anchor_square (E : FockHilbert a ≃ₗ[ℂ] FockHilbert a)
    (x : RawSource a s Ω n (FockHilbert a) M) (program : Program a Ω n) (question : Question a Ω n) :
    reader a s Ω n M (SSMOriginalReceivingResponseChartTransport.changeSource a s Ω n (FockHilbert a) M E x)
      (program.map (SSMOriginalReceivingPhaseChartReception.operation a Ω n E)) (chartQuestion a Ω n E question) =
      reader a s Ω n M x program question := by
  cases question with
  | qualification future =>
      change decide (historyGate a s Ω n M _) = decide (historyGate a s Ω n M _)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      simpa only [SSMOriginalReceivingPhaseChartReception.history,List.map_append] using
        SSMOriginalReceivingPhaseChartReception.actual_original_history_status_square a s Ω n M E
          (⟨x,program ++ future⟩ : History a s Ω n M)
  | failure future claimed =>
      simp only [reader,chartQuestion,←List.map_append,
        SSMOriginalReceivingPhaseChartReception.actual_all_enriched_first_failures_exact]

theorem actual_original_occurrence_never_relicensed
    (x : RawSource a s Ω n (FockHilbert a) M) (program extra : Program a Ω n) (index : Nat)
    (failed : firstFailure a s Ω n M program x = some index) :
    reader a s Ω n M x (program ++ extra) (.failure [] (some index)) = true ∧
      reader a s Ω n M x (program ++ extra) (.qualification []) ≠ true := by
  have retained := SSMOriginalReceivingPhaseHistories.actual_history_failure_never_repaired
    a s Ω n M (⟨x,program⟩ : History a s Ω n M) index failed extra
  constructor
  · apply (actual_failure_question_is_original_occurrence a s Ω n M x (program ++ extra) [] _).mpr
    simpa only [List.append_nil] using retained.1
  · intro repaired
    apply retained.2
    simpa only [reader,decide_eq_true_eq,List.append_nil] using repaired

end SSMOriginalReceivingR1PhaseRoleMember
