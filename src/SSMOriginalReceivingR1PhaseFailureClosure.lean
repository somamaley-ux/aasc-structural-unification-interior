import SSMOriginalReceivingR1PhaseRoleMember

/-! Original R1's no-repair duty for EVERY failed declared history status,
including an initially unqualified original source with no failed operation.
Exact stored first-failure retention is a stronger independent component when
such an occurrence exists. Current source repair never rewrites the original
history's initial qualification. No generic assertion about current raw gate
being permanently false is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalReceivingR1PhaseFailureClosure
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open SSMOriginalReceivingRawResponseGrammar (RawSource)
open SSMOriginalReceivingWeylPartialPhaseUse (Operation)
open SSMOriginalReceivingPhaseHistories
open SSMOriginalReceivingR1PhaseRoleMember (reader)
open AASC.KernelReference
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (M : Type)

theorem actual_enriched_history_gate_is_prefix_closed
    (h : History a s Ω n M) (word : List (Operation a Ω n))
    (positive : historyGate a s Ω n M (append a s Ω n M h word)) :
    historyGate a s Ω n M h :=
  ⟨positive.1,actual_no_failure_prefix a s Ω n M h.program word h.original positive.2⟩

theorem actual_every_failed_original_status_is_irreversible
    (h : History a s Ω n M) (failed : ¬historyGate a s Ω n M h)
    (word : List (Operation a Ω n)) : ¬historyGate a s Ω n M (append a s Ω n M h word) :=
  fun positive => failed (actual_enriched_history_gate_is_prefix_closed a s Ω n M h word positive)

theorem actual_public_failed_standing_cannot_be_postprocessed
    (h : History a s Ω n M)
    (failed : ¬(ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n M)).Standing (h,[]))
    (word : List (Operation a Ω n)) :
    ¬(ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n M)).Standing (h,word) := by
  rw [actual_public_standing_iff,append_nil] at failed
  rw [actual_public_standing_iff]
  exact actual_every_failed_original_status_is_irreversible a s Ω n M h failed word

theorem actual_reader_separates_failed_extensions_from_positive_histories
    (x : RawSource a s Ω n (FockHilbert a) M) (program extra positiveProgram : List (Operation a Ω n))
    (failed : ¬historyGate a s Ω n M ⟨x,program⟩)
    (positive : historyGate a s Ω n M ⟨x,positiveProgram⟩) :
    reader a s Ω n M x (program ++ extra) ≠ reader a s Ω n M x positiveProgram := by
  intro collapsed
  have atCurrent := congrFun collapsed (.qualification [])
  have leftFailed := actual_every_failed_original_status_is_irreversible a s Ω n M
    (⟨x,program⟩ : History a s Ω n M) failed extra
  have rightTrue : reader a s Ω n M x positiveProgram (.qualification []) = true := by
    simpa only [SSMOriginalReceivingR1PhaseRoleMember.reader,List.append_nil,decide_eq_true_eq] using positive
  have leftTrue := atCurrent.trans rightTrue
  apply leftFailed
  simpa only [SSMOriginalReceivingR1PhaseRoleMember.reader,List.append_nil,decide_eq_true_eq] using leftTrue

end SSMOriginalReceivingR1PhaseFailureClosure
