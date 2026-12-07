import SSMCommonBosonicDensityCombinedLaw
import SSMOriginalReceivingNeutralHistories

/-! Actual partial execution on the formed SAME-EH law source. The original
neutral source is executed by its original partial operation. The point and
formed connection/Higgs functions remain literal operands; every metric law
reader is recomputed from the resulting original EH operand. This is a
conservative source extension, not a physical source-admission premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace SSMOriginalCurrentLawSource
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.BosonicJet
open SSMOriginalReceivingNeutralHistories

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

abbrev Source := SameEHSource a s Ω n I
abbrev Word := List (SourceOperation Ω n)

def replaceOriginal (x : Source a s Ω n I) (original : NeutralSource a s Ω n I) :
    Source a s Ω n I := {x with original := original}

def execute (operation : SourceOperation Ω n) (x : Source a s Ω n I) :
    Option (Source a s Ω n I) :=
  (neutralExecute a s Ω n I operation x.original).map (replaceOriginal a s Ω n I x)

def run : Word Ω n → Source a s Ω n I → Option (Source a s Ω n I)
  | [],x => some x
  | operation::rest,x => (execute a s Ω n I operation x).bind (run rest)

def firstFailure : Word Ω n → Source a s Ω n I → Option ℕ
  | [],_ => none
  | operation::rest,x => match execute a s Ω n I operation x with
    | none => some 0
    | some next => (firstFailure rest next).map Nat.succ

theorem actual_partial_original_square (operation : SourceOperation Ω n)
    (x : Source a s Ω n I) :
    (execute a s Ω n I operation x).map SameEHSource.original =
      neutralExecute a s Ω n I operation x.original := by
  cases step : neutralExecute a s Ω n I operation x.original <;>
    simp only [execute,step,Option.map_none,Option.map_some,replaceOriginal]

theorem actual_original_domain_exact (operation : SourceOperation Ω n)
    (x : Source a s Ω n I) :
    (execute a s Ω n I operation x).isSome =
      (neutralExecute a s Ω n I operation x.original).isSome := by
  simp only [execute,Option.isSome_map]

theorem actual_formed_operands_retained (operation : SourceOperation Ω n)
    (x next : Source a s Ω n I) (success : execute a s Ω n I operation x = some next) :
    next.point = x.point ∧ HEq next.connection x.connection ∧ HEq next.higgs x.higgs := by
  unfold execute at success
  cases step : neutralExecute a s Ω n I operation x.original with
  | none => simp only [step,Option.map_none] at success; contradiction
  | some original =>
      simp only [step,Option.map_some,Option.some.injEq] at success
      cases success
      exact ⟨rfl,HEq.rfl,HEq.rfl⟩

theorem actual_run_is_original_run (word : Word Ω n) (x : Source a s Ω n I) :
    run a s Ω n I word x =
      (neutralRun a s Ω n I word x.original).map (replaceOriginal a s Ω n I x) := by
  induction word generalizing x with
  | nil => rfl
  | cons operation rest ih =>
      cases step : neutralExecute a s Ω n I operation x.original with
      | none => simp only [run,execute,step,Option.map_none,Option.bind_none,neutralRun]
      | some original =>
          simp only [run,execute,step,Option.map_some,Option.bind_some,neutralRun]
          rw [ih]
          rfl

theorem actual_all_word_original_square (word : Word Ω n) (x : Source a s Ω n I) :
    (run a s Ω n I word x).map SameEHSource.original =
      neutralRun a s Ω n I word x.original := by
  rw [actual_run_is_original_run]
  cases neutralRun a s Ω n I word x.original <;> rfl

theorem actual_exact_original_first_failure (word : Word Ω n) (x : Source a s Ω n I) :
    firstFailure a s Ω n I word x = neutralFirstFailure a s Ω n I word x.original := by
  induction word generalizing x with
  | nil => rfl
  | cons operation rest ih =>
      cases step : neutralExecute a s Ω n I operation x.original with
      | none => simp only [firstFailure,execute,step,Option.map_none,neutralFirstFailure]
      | some original =>
          simp only [firstFailure,execute,step,Option.map_some,neutralFirstFailure]
          exact congrArg (Option.map Nat.succ) (ih (replaceOriginal a s Ω n I x original))

theorem actual_run_append (first second : Word Ω n) (x : Source a s Ω n I) :
    run a s Ω n I (first++second) x =
      (run a s Ω n I first x).bind (run a s Ω n I second) := by
  induction first generalizing x with
  | nil => rfl
  | cons operation rest ih =>
      simp only [List.cons_append,run]
      cases execute a s Ω n I operation x with
      | none => rfl
      | some next => exact ih next

structure History where
  original : Source a s Ω n I
  program : Word Ω n

def append (history : History a s Ω n I) (word : Word Ω n) : History a s Ω n I :=
  ⟨history.original,history.program++word⟩

def forgetHistory (history : History a s Ω n I) : NeutralHistory a s Ω n I :=
  ⟨history.original.original,history.program⟩

def historyGate (history : History a s Ω n I) : Prop :=
  neutralSourceGate a s Ω n I history.original.original ∧
    firstFailure a s Ω n I history.program history.original = none

theorem actual_history_gate_is_original_gate (history : History a s Ω n I) :
    historyGate a s Ω n I history ↔ enrichedGate a s Ω n I (forgetHistory a s Ω n I history) := by
  unfold historyGate enrichedGate forgetHistory
  rw [actual_exact_original_first_failure]

theorem actual_no_failure_iff_endpoint (word : Word Ω n) (x : Source a s Ω n I) :
    firstFailure a s Ω n I word x = none ↔ ∃ endpoint,run a s Ω n I word x = some endpoint := by
  rw [actual_exact_original_first_failure,actual_run_is_original_run]
  constructor
  · intro noFailure
    obtain ⟨endpoint,success⟩ := (neutral_no_failure_iff_actual_endpoint a s Ω n I word x.original).mp noFailure
    exact ⟨replaceOriginal a s Ω n I x endpoint,by rw [success];rfl⟩
  · rintro ⟨endpoint,success⟩
    apply (neutral_no_failure_iff_actual_endpoint a s Ω n I word x.original).mpr
    cases step : neutralRun a s Ω n I word x.original with
    | none => simp only [step,Option.map_none] at success;contradiction
    | some original => exact ⟨original,rfl⟩

theorem actual_failed_occurrence_is_not_relicensed (history : History a s Ω n I)
    (index : ℕ) (failed : firstFailure a s Ω n I history.program history.original = some index)
    (extra : Word Ω n) :
    firstFailure a s Ω n I (append a s Ω n I history extra).program history.original = some index ∧
      ¬historyGate a s Ω n I (append a s Ω n I history extra) := by
  have oldFailed : enrichedFirstFailure a s Ω n I (forgetHistory a s Ω n I history) = some index := by
    simpa only [enrichedFirstFailure,forgetHistory,actual_exact_original_first_failure] using failed
  have retained := actual_enriched_failure_never_repaired a s Ω n I _ index oldFailed extra
  constructor
  · simpa only [actual_exact_original_first_failure,enrichedFirstFailure,forgetHistory,
      SSMOriginalReceivingNeutralHistories.append,append] using retained.1
  · intro positive
    exact retained.2 ((actual_history_gate_is_original_gate a s Ω n I _).mp positive)

end SSMOriginalCurrentLawSource
