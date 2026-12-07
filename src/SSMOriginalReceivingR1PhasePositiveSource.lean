import SSMOriginalReceivingR1PhaseRoleMember
import SSMOriginalReceivingNativeWeylPopulation

/-! Actual inhabited, participating SAME-original source for the received
standing/failure role. Erasing the operative response keeps current Base
positive but destroys an actual future phase use. A one-step correction made
BEFORE that failed use restores the LITERAL complete current source and ALL
future 069 executions, including old/native/metric and phase questions.
Once the failed phase occurrence has happened, every later correction retains
its original index. This is not a physical resource estimate or a declaration
that all candidate raw probes have original physical/PSM admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR1PhasePositiveSource
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource gate)
open SSMOriginalReceivingNativeWeylComparison (Label edgePhase)
open SSMOriginalReceivingWeylPartialPhaseUse
open SSMOriginalReceivingPhaseHistories (History historyGate)
attribute [local instance] Classical.propDecidable
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

def eraseWord : List (Operation a Ω n) := [.original (.linear 0)]
def restoreWord (x : RawSource a s Ω n (FockHilbert a) M) : List (Operation a Ω n) :=
  [.original (.translate x.response)]
def erased (x : RawSource a s Ω n (FockHilbert a) M) : RawSource a s Ω n (FockHilbert a) M :=
  {x with response := 0}

theorem actual_erasure_is_an_existing_total_primitive
    (x : RawSource a s Ω n (FockHilbert a) M) :
    execute a s Ω n M (.original (.linear 0)) x = some (erased a s Ω n M x) := rfl

theorem actual_before_failure_correction_restores_whole_source
    (x : RawSource a s Ω n (FockHilbert a) M) :
    execute a s Ω n M (.original (.translate x.response)) (erased a s Ω n M x) = some x := by
  simp only [execute,SSMOriginalReceivingRawResponseGrammar.execute,erased,zero_add]

theorem actual_joint_restoration_for_all_enriched_future_tests
    (x : RawSource a s Ω n (FockHilbert a) M) (future : List (Operation a Ω n)) :
    run a s Ω n M (eraseWord a Ω n ++ restoreWord a s Ω n M x ++ future) x =
      run a s Ω n M future x := by
  simp only [eraseWord,restoreWord,List.cons_append,List.nil_append,run,
    actual_erasure_is_an_existing_total_primitive,Option.bind_some,
    actual_before_failure_correction_restores_whole_source]

theorem actual_erasure_keeps_current_history_positive
    (x : RawSource a s Ω n (FockHilbert a) M) (positive : gate a s Ω n (FockHilbert a) M x) :
    historyGate a s Ω n M (⟨x,[]⟩ : History a s Ω n M) ∧
      historyGate a s Ω n M (⟨x,eraseWord a Ω n⟩ : History a s Ω n M) := by
  simp only [historyGate,eraseWord,firstFailure,actual_erasure_is_an_existing_total_primitive,
    Option.map_none,and_true,and_self]
  exact positive

theorem actual_nonzero_phase_step (x : RawSource a s Ω n (FockHilbert a) M)
    (nonzero : x.response ≠ 0) (g h : Label) :
    execute a s Ω n M (.phase g h) x = some x := by
  rw [execute,(actual_phase_use_is_fixed_paths_readback a s Ω n M g h x).mpr nonzero]
  rfl

theorem actual_positive_future_use_and_disturbed_failure
    (x : RawSource a s Ω n (FockHilbert a) M) (nonzero : x.response ≠ 0)
    (g h : Label) :
    firstFailure a s Ω n M [.phase g h] x = none ∧
      firstFailure a s Ω n M (eraseWord a Ω n ++ [.phase g h]) x = some 1 := by
  simp only [eraseWord,List.cons_append,List.nil_append,firstFailure,
    actual_erasure_is_an_existing_total_primitive,actual_nonzero_phase_step a s Ω n M x nonzero g h]
  simp [execute,phaseUse,erased]

theorem actual_currently_positive_source_has_role_distinction
    (x : RawSource a s Ω n (FockHilbert a) M) (positive : gate a s Ω n (FockHilbert a) M x)
    (nonzero : x.response ≠ 0) (g h : Label) :
    SSMOriginalReceivingR1PhaseRoleMember.reader a s Ω n M x [] ≠
      SSMOriginalReceivingR1PhaseRoleMember.reader a s Ω n M x (eraseWord a Ω n) := by
  have contrast := actual_positive_future_use_and_disturbed_failure a s Ω n M x nonzero g h
  intro collapsed
  have atUse := congrFun collapsed (.qualification [.phase g h])
  change decide (historyGate a s Ω n M ⟨x,[] ++ [.phase g h]⟩) =
    decide (historyGate a s Ω n M ⟨x,eraseWord a Ω n ++ [.phase g h]⟩) at atUse
  simp only [historyGate,List.nil_append,contrast.1,contrast.2,positive] at atUse
  simp at atUse

theorem actual_failed_original_occurrence_survives_every_correction
    (x : RawSource a s Ω n (FockHilbert a) M) (nonzero : x.response ≠ 0)
    (g h : Label) (extra : List (Operation a Ω n)) :
    firstFailure a s Ω n M ((eraseWord a Ω n ++ [.phase g h]) ++ extra) x = some 1 :=
  SSMOriginalReceivingPhaseHistories.actual_first_failure_never_erased a s Ω n M
    (eraseWord a Ω n ++ [.phase g h]) extra x 1
    (actual_positive_future_use_and_disturbed_failure a s Ω n M x nonzero g h).2

theorem actual_prepared_source_constructs_positive_participation
    {I : Type} [Fintype I] (Y : AASCKleinGordon.StructuralSM.ChargedSM.YukawaParameters I)
    (retained : M) (g h : Label) :
    let x := SSMOriginalReceivingNativeWeylPopulation.preparedSource a s Ω n M Y retained
    historyGate a s Ω n M (⟨x,[]⟩ : History a s Ω n M) ∧
      historyGate a s Ω n M (⟨x,eraseWord a Ω n⟩ : History a s Ω n M) ∧
      SSMOriginalReceivingR1PhaseRoleMember.reader a s Ω n M x [] ≠
        SSMOriginalReceivingR1PhaseRoleMember.reader a s Ω n M x (eraseWord a Ω n) := by
  let x := SSMOriginalReceivingNativeWeylPopulation.preparedSource a s Ω n M Y retained
  have gateX := SSMOriginalReceivingNativeWeylPopulation.actual_prepared_source_gate a s Ω n M Y retained
  have nonzero : x.response ≠ 0 := SSMOriginalReceivingNativeWeylPopulation.actual_prepared_response_nonzero a
  exact ⟨(actual_erasure_keeps_current_history_positive a s Ω n M x gateX).1,
    (actual_erasure_keeps_current_history_positive a s Ω n M x gateX).2,
    actual_currently_positive_source_has_role_distinction a s Ω n M x gateX nonzero g h⟩

end SSMOriginalReceivingR1PhasePositiveSource
