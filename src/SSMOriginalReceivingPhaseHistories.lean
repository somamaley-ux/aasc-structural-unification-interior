import SSMOriginalReceivingWeylPartialPhaseUse
import KernelReference.ObjecthoodNecessity

/-! Existing partial phase grammar received as a same-original history regime.
All operations are the frozen 069 constructors. The original whole Base/cargo
and failed occurrence remain in the history; positive initial Base does not
supply a missing phase domain. Public Kernel standing below is the standing
of this declared actual partial-use incidence, not full physical admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingPhaseHistories
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource gate)
open SSMOriginalReceivingWeylPartialPhaseUse
open AASC.KernelReference AASC.Instances.KernelPaper.Manuscript
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)
theorem actual_run_append (one two : List (Operation a Ω n)) (x : RawSource a s Ω n (FockHilbert a) M) :
    run a s Ω n M (one ++ two) x =
      (run a s Ω n M one x).bind (run a s Ω n M two) := by
  induction one generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append,run]
      cases result : execute a s Ω n M op x with
      | none => rfl
      | some next => exact ih next

theorem actual_first_failure_never_erased (one two : List (Operation a Ω n))
    (x : RawSource a s Ω n (FockHilbert a) M) (index : Nat)
    (failed : firstFailure a s Ω n M one x = some index) :
    firstFailure a s Ω n M (one ++ two) x = some index := by
  induction one generalizing x index with
  | nil => simp [firstFailure] at failed
  | cons op rest ih =>
      cases result : execute a s Ω n M op x with
      | none => simpa [firstFailure,result] using failed
      | some next =>
          cases failure : firstFailure a s Ω n M rest next with
          | none => simp [firstFailure,result,failure] at failed
          | some k =>
              have later := ih next k failure
              simpa [firstFailure,result,failure,later] using failed

theorem actual_no_failure_iff_endpoint (word : List (Operation a Ω n))
    (x : RawSource a s Ω n (FockHilbert a) M) :
    firstFailure a s Ω n M word x = none ↔ ∃ endpoint, run a s Ω n M word x = some endpoint := by
  induction word generalizing x with
  | nil => simp [firstFailure,run]
  | cons op rest ih =>
      cases result : execute a s Ω n M op x with
      | none => simp [firstFailure,run,result]
      | some next => simpa [firstFailure,run,result] using ih next

theorem actual_no_failure_prefix (one two : List (Operation a Ω n))
    (x : RawSource a s Ω n (FockHilbert a) M) (positive : firstFailure a s Ω n M (one ++ two) x = none) :
    firstFailure a s Ω n M one x = none := by
  cases failure : firstFailure a s Ω n M one x with
  | none => rfl
  | some index =>
      have retained := actual_first_failure_never_erased a s Ω n M one two x index failure
      rw [positive] at retained
      simp at retained

structure History where
  original : RawSource a s Ω n (FockHilbert a) M
  program : List (Operation a Ω n)

def append (history : History a s Ω n M) (word : List (Operation a Ω n)) :
    History a s Ω n M := ⟨history.original,history.program ++ word⟩

def historyGate (history : History a s Ω n M) : Prop :=
  gate a s Ω n (FockHilbert a) M history.original ∧ firstFailure a s Ω n M history.program history.original = none

def historyFailure (history : History a s Ω n M) : Option Nat :=
  firstFailure a s Ω n M history.program history.original

theorem actual_history_failure_never_repaired (history : History a s Ω n M) (index : Nat)
    (failed : historyFailure a s Ω n M history = some index) (word : List (Operation a Ω n)) :
    historyFailure a s Ω n M (append a s Ω n M history word) = some index ∧
      ¬historyGate a s Ω n M (append a s Ω n M history word) := by
  have retained := actual_first_failure_never_erased a s Ω n M history.program word history.original index failed
  refine ⟨retained,?_⟩
  intro positive
  have none := positive.2
  change firstFailure a s Ω n M (history.program ++ word) history.original = Option.none at none
  rw [retained] at none
  simp at none


theorem append_nil (h : History a s Ω n M) : append a s Ω n M h [] = h := by
  cases h
  simp [append]

theorem append_assoc (h : History a s Ω n M) (u v : List (Operation a Ω n)) :
    append a s Ω n M (append a s Ω n M h u) v = append a s Ω n M h (u ++ v) := by
  cases h
  simp [append,List.append_assoc]

def useResult (h : History a s Ω n M) (word : List (Operation a Ω n)) : Option Unit :=
  if historyGate a s Ω n M (append a s Ω n M h word) then some () else none

def useIncidence : IncidenceNecessity.Incidence
    (History a s Ω n M) (List (Operation a Ω n)) (fun _ => Unit) :=
  fun h word result => useResult a s Ω n M h word = some result

theorem actual_qualification_iff (h : History a s Ω n M) (word : List (Operation a Ω n)) :
    IncidenceNecessity.Qualified (useIncidence a s Ω n M) h word ↔
      historyGate a s Ω n M (append a s Ω n M h word) := by
  simp only [IncidenceNecessity.Qualified,useIncidence,useResult]
  by_cases positive : historyGate a s Ω n M (append a s Ω n M h word)
  · simp [positive]
  · simp [positive]

theorem actual_public_standing_iff (h : History a s Ω n M) (word : List (Operation a Ω n)) :
    (ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n M)).Standing (h,word) ↔
      historyGate a s Ω n M (append a s Ω n M h word) :=
  (ObjecthoodNecessity.canonical_standing_iff_original_qualification _ h word).trans
    (actual_qualification_iff a s Ω n M h word)

theorem actual_original_phase_failure_is_not_relicensed
    (x : RawSource a s Ω n (FockHilbert a) M) (zero : x.response = 0)
    (g h : SSMOriginalReceivingNativeWeylComparison.Label) (extra : List (Operation a Ω n)) :
    historyFailure a s Ω n M ⟨x,.phase g h :: extra⟩ = some 0 ∧
      ¬(ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n M)).Standing
        (⟨x,[]⟩,.phase g h :: extra) := by
  have failed := actual_failed_phase_use_is_not_repaired a s Ω n M g h x zero extra
  refine ⟨failed.1,?_⟩
  rw [actual_public_standing_iff]
  intro positive
  have none := positive.2
  change firstFailure a s Ω n M (.phase g h :: extra) x = Option.none at none
  rw [failed.1] at none
  simp at none

end SSMOriginalReceivingPhaseHistories
