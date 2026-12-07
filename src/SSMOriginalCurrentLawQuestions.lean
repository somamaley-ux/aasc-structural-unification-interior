import SSMOriginalCurrentLawSource
import SSMFermionJetDensityCurrent

/-! Conservative current-law questions at actual source endpoints. Polynomial
fermion/charged/common outputs retain their complete exterior-algebra sorts.
No odd generator is evaluated as a scalar. Every old neutral context question
is retained, and all new questions are closed under the actual partial source
operations before any licensing or quotient is constructed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSMOriginalCurrentLawQuestions
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM
open RetainedSource BosonicJet GradedGauge CommonBosonicJet CommonBosonicDensity
open SSMOriginalCurrentLawSource

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

inductive Question (Ω : Opens CoordinatePoint) (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  | old : SRContextQuery (NeutralQuestion Ω n I) (SourceOperation Ω n) → Question Ω n I
  | chargedPolynomial | fermionPolynomial | commonPolynomial
  | higgsDensity | yangMillsComponents | bosonicDensity
  | higgsCurrent : HiggsConnectionJet → Question Ω n I
  | fermionCurrent : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ → Question Ω n I

def Value : Question Ω n I → Type
  | .old q => srContextValue (NeutralValue a s Ω n I) q
  | .chargedPolynomial => ChargedSM.LawAlgebra I
  | .fermionPolynomial => FermionJetLaw I
  | .commonPolynomial => CommonJetLaw I
  | .higgsDensity => ℝ
  | .yangMillsComponents => Fin 3 → ℝ
  | .bosonicDensity => ℝ
  | .higgsCurrent _ => ℝ
  | .fermionCurrent _ => FermionJetLaw I

def observe (law : LocalLaw.LocalLawParameters) (x : Source a s Ω n I) :
    (question : Question Ω n I) → Value a s Ω n I question
  | .old question => neutralCompleteObserve a s Ω n I law x.original question
  | .chargedPolynomial => physicalChargedLaw I (representedChargedParameters a s Ω n I x.original)
  | .fermionPolynomial => sameEHFermionPolynomial a s Ω n I x
  | .commonPolynomial => commonSameEHLocalLaw a s Ω n I law x
  | .higgsDensity => sameEHHiggsDensity a s Ω n I law x
  | .yangMillsComponents => sameEHYangMillsDensities a s Ω n I law x
  | .bosonicDensity => sameEHBosonicDensity a s Ω n I law x
  | .higgsCurrent direction => sameEHHiggsCurrent a s Ω n I law x direction
  | .fermionCurrent direction => fermionEHCurrentDensity I
      x.original.old.data.metric.val x.original.old.data.metric.property x.point direction

abbrev CompleteQuestion := SRContextQuery (Question Ω n I) (SourceOperation Ω n)
abbrev CompleteValue (question : CompleteQuestion Ω n I) := srContextValue (Value a s Ω n I) question

def completeObserve (law : LocalLaw.LocalLawParameters) :=
  srCompleteOriginalContextObserve (observe a s Ω n I law) (execute a s Ω n I)

def answers (law : LocalLaw.LocalLawParameters) (history : History a s Ω n I)
    (question : CompleteQuestion Ω n I) : Option (CompleteValue a s Ω n I question) :=
  (run a s Ω n I history.program history.original).map
    (fun endpoint => completeObserve a s Ω n I law endpoint question)

theorem actual_old_question_retraction (law : LocalLaw.LocalLawParameters)
    (history : History a s Ω n I)
    (question : SRContextQuery (NeutralQuestion Ω n I) (SourceOperation Ω n)) :
    answers a s Ω n I law history (.original (.old question)) =
      (SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I history.program history.original.original).map
        (fun endpoint => neutralCompleteObserve a s Ω n I law endpoint question) := by
  unfold answers
  rw [actual_run_is_original_run]
  cases SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I history.program history.original.original <;> rfl

theorem actual_question_response_is_partial_endpoint (law : LocalLaw.LocalLawParameters)
    (history : History a s Ω n I) (question : Question Ω n I) :
    answers a s Ω n I law history (.original question) =
      (run a s Ω n I history.program history.original).map
        (fun endpoint => observe a s Ω n I law endpoint question) := rfl

theorem actual_domain_question_is_computed_execution (law : LocalLaw.LocalLawParameters)
    (x : Source a s Ω n I) (operation : SourceOperation Ω n) :
    completeObserve a s Ω n I law x (.domain operation) =
      (neutralExecute a s Ω n I operation x.original).isSome :=
  actual_original_domain_exact a s Ω n I operation x

theorem actual_every_future_question_uses_actual_partial_step (law : LocalLaw.LocalLawParameters)
    (x : Source a s Ω n I) (operation : SourceOperation Ω n) (question : CompleteQuestion Ω n I) :
    completeObserve a s Ω n I law x (.after operation question) =
      (execute a s Ω n I operation x).map
        (fun endpoint => completeObserve a s Ω n I law endpoint question) := rfl

theorem actual_program_response_square (law : LocalLaw.LocalLawParameters)
    (history : History a s Ω n I) (extra : Word Ω n) (question : CompleteQuestion Ω n I) :
    answers a s Ω n I law (append a s Ω n I history extra) question =
      (run a s Ω n I history.program history.original).bind
        (fun endpoint => (run a s Ω n I extra endpoint).map
          (fun final => completeObserve a s Ω n I law final question)) := by
  unfold answers append
  rw [actual_run_append]
  cases run a s Ω n I history.program history.original <;> rfl

theorem actual_current_law_uses_same_original_eh (x : Source a s Ω n I) :
    sameEHMetric a s Ω n I x = originalEHActMetric x.original.old.data.metric.val x.point := rfl

theorem actual_common_reader_retains_full_fermion_output (law : LocalLaw.LocalLawParameters)
    (x : Source a s Ω n I) :
    commonFermionLawRetract I (commonFermionLawInclude I
      (observe a s Ω n I law x .fermionPolynomial)) =
      observe a s Ω n I law x .fermionPolynomial := by
  exact actual_common_fermion_law_retraction I _

theorem actual_charged_reader_recovers_current_coefficients (law : LocalLaw.LocalLawParameters)
    (x : Source a s Ω n I) :
    physicalDiracCoefficients I (observe a s Ω n I law x .chargedPolynomial) =
      representedChargedParameters a s Ω n I x.original :=
  physical_dirac_coefficients_recover I _

theorem actual_charged_coefficient_recovery_after_every_partial_program
    (law : LocalLaw.LocalLawParameters) (history : History a s Ω n I) :
    (answers a s Ω n I law history (.original .chargedPolynomial)).map
      (physicalDiracCoefficients I) =
      (run a s Ω n I history.program history.original).map
        (fun endpoint => representedChargedParameters a s Ω n I endpoint.original) := by
  unfold answers
  cases result : run a s Ω n I history.program history.original with
  | none => rfl
  | some endpoint =>
      exact congrArg some (actual_charged_reader_recovers_current_coefficients a s Ω n I law endpoint)

end SSMOriginalCurrentLawQuestions
