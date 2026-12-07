import SSMOriginalReceivingRawResponseGrammar

/-! Actual histories and positive/positive consequence for the new neutral
response grammar. The scalar witness constructs a nonzero response; it does
not count dimensions or posit a particle/SM assignment. Translation changes
an ACTUAL old continuation domain. Correction restores the complete current
source and every future execution while retaining the original history log.
An already failed occurrence keeps its exact index under every correction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSMOriginalReceivingRawResponseHistory
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (V M : Type) [AddCommGroup V] [Module ℂ V]

theorem actual_run_append (one two : List (ResponseOperation Ω n V)) (x : RawSource a s Ω n V M) :
    run a s Ω n V M (one ++ two) x =
      (run a s Ω n V M one x).bind (run a s Ω n V M two) := by
  induction one generalizing x with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append,run]
      cases result : execute a s Ω n V M op x with
      | none => rfl
      | some next => exact ih next

theorem actual_first_failure_never_erased (one two : List (ResponseOperation Ω n V))
    (x : RawSource a s Ω n V M) (index : Nat)
    (failed : firstFailure a s Ω n V M one x = some index) :
    firstFailure a s Ω n V M (one ++ two) x = some index := by
  induction one generalizing x index with
  | nil => simp [firstFailure] at failed
  | cons op rest ih =>
      cases result : execute a s Ω n V M op x with
      | none => simpa [firstFailure,result] using failed
      | some next =>
          cases failure : firstFailure a s Ω n V M rest next with
          | none => simp [firstFailure,result,failure] at failed
          | some k =>
              have later := ih next k failure
              simpa [firstFailure,result,failure,later] using failed

theorem actual_no_failure_iff_endpoint (word : List (ResponseOperation Ω n V))
    (x : RawSource a s Ω n V M) :
    firstFailure a s Ω n V M word x = none ↔ ∃ endpoint, run a s Ω n V M word x = some endpoint := by
  induction word generalizing x with
  | nil => simp [firstFailure,run]
  | cons op rest ih =>
      cases result : execute a s Ω n V M op x with
      | none => simp [firstFailure,run,result]
      | some next => simpa [firstFailure,run,result] using ih next

theorem actual_no_failure_prefix (one two : List (ResponseOperation Ω n V))
    (x : RawSource a s Ω n V M) (positive : firstFailure a s Ω n V M (one ++ two) x = none) :
    firstFailure a s Ω n V M one x = none := by
  cases failure : firstFailure a s Ω n V M one x with
  | none => rfl
  | some index =>
      have retained := actual_first_failure_never_erased a s Ω n V M one two x index failure
      rw [positive] at retained
      simp at retained

structure History where
  original : RawSource a s Ω n V M
  program : List (ResponseOperation Ω n V)

def append (history : History a s Ω n V M) (word : List (ResponseOperation Ω n V)) :
    History a s Ω n V M := ⟨history.original,history.program ++ word⟩

def historyGate (history : History a s Ω n V M) : Prop :=
  gate a s Ω n V M history.original ∧ firstFailure a s Ω n V M history.program history.original = none

def historyFailure (history : History a s Ω n V M) : Option Nat :=
  firstFailure a s Ω n V M history.program history.original

theorem actual_history_failure_never_repaired (history : History a s Ω n V M) (index : Nat)
    (failed : historyFailure a s Ω n V M history = some index) (word : List (ResponseOperation Ω n V)) :
    historyFailure a s Ω n V M (append a s Ω n V M history word) = some index ∧
      ¬historyGate a s Ω n V M (append a s Ω n V M history word) := by
  have retained := actual_first_failure_never_erased a s Ω n V M history.program word history.original index failed
  refine ⟨retained,?_⟩
  intro positive
  have none := positive.2
  change firstFailure a s Ω n V M (history.program ++ word) history.original = Option.none at none
  rw [retained] at none
  simp at none

def scalarSource {I : Type} [Fintype I] (Y : ChargedSM.YukawaParameters I) (retained : M) :
    RawSource a s Ω n ℂ M := ⟨fromRetained a s Ω n (preparedRawSource a s Ω n I Y),retained,1⟩

theorem actual_scalar_source_positive {I : Type} [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (retained : M) :
    gate a s Ω n ℂ M (scalarSource a s Ω n M Y retained) := prepared_raw_source_gate a s Ω n I Y

def disturbed (x : RawSource a s Ω n ℂ M) : RawSource a s Ω n ℂ M :=
  {x with response := x.response - 1}

def scalarProbe : ResponseOperation Ω n ℂ := .compare (LinearMap.id) (1/2)

theorem actual_response_perturbation (x : RawSource a s Ω n ℂ M) :
    execute a s Ω n ℂ M (.translate (-1)) x = some (disturbed a s Ω n M x) := by
  simp only [SSMOriginalReceivingRawResponseGrammar.execute,disturbed,sub_eq_add_neg]

theorem actual_response_correction (x : RawSource a s Ω n ℂ M) :
    execute a s Ω n ℂ M (.translate 1) (disturbed a s Ω n M x) = some x := by
  simp only [SSMOriginalReceivingRawResponseGrammar.execute,disturbed,sub_add_cancel]

theorem actual_full_future_response_restoration (x : RawSource a s Ω n ℂ M)
    (word : List (ResponseOperation Ω n ℂ)) :
    run a s Ω n ℂ M ([.translate (-1),.translate 1] ++ word) x = run a s Ω n ℂ M word x := by
  simp only [List.cons_append,List.nil_append,run,actual_response_perturbation,Option.bind_some,
    actual_response_correction]

theorem actual_response_positive_role_contrast {I : Type} [Fintype I]
    (Y : ChargedSM.YukawaParameters I) (retained : M) :
    gate a s Ω n ℂ M (scalarSource a s Ω n M Y retained) ∧
    gate a s Ω n ℂ M (disturbed a s Ω n M (scalarSource a s Ω n M Y retained)) ∧
    (execute a s Ω n ℂ M (scalarProbe Ω n) (scalarSource a s Ω n M Y retained)).isSome = true ∧
    (execute a s Ω n ℂ M (scalarProbe Ω n)
      (disturbed a s Ω n M (scalarSource a s Ω n M Y retained))).isSome = false := by
  refine ⟨actual_scalar_source_positive a s Ω n M Y retained,
    actual_scalar_source_positive a s Ω n M Y retained,?_,?_⟩
  · unfold scalarProbe
    rw [actual_response_comparison_domain]
    norm_num [scalarSource,scalarProbe]
  · have fails : ¬ (execute a s Ω n ℂ M (scalarProbe Ω n)
        (disturbed a s Ω n M (scalarSource a s Ω n M Y retained))).isSome = true := by
      unfold scalarProbe
      rw [actual_response_comparison_domain]
      norm_num [scalarSource,scalarProbe,disturbed]
    exact Bool.eq_false_iff.mpr fails

theorem actual_response_probe_is_original_old_work (x : RawSource a s Ω n V M)
    (form : V →ₗ[ℂ] ℂ) (threshold : ℝ) :
    (execute a s Ω n V M (.compare form threshold) x).map (fun y => y.base.old) =
      AASCKleinGordon.OperationalSR.networkOperation a s Ω n
        (.extend ((form x.response).re-threshold)) x.base.old := by
  simp [SSMOriginalReceivingRawResponseGrammar.execute,baseStep,Option.map_map,Function.comp_def]

end SSMOriginalReceivingRawResponseHistory
