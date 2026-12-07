import SSMOriginalCurrentLawQuestions
import SSMOriginalReceivingNeutralMetricTask

/-! Canonical public original-use licensing for the computed current-law
extension. All old neutral questions and the full charged/fermion/common
polynomial plus formed Higgs/YM/current outputs are read at ACTUAL partial
endpoints. The same original gate and exact failed occurrence are retained.
No physical-source/seven-role admission, preferred metric, or agreement
certificate is supplied by the new source fields. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace SSMOriginalCurrentLawCanonical

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCMetricConstruction
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASCMetricityOrderAudit
open AASC.KernelReference

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

abbrev WholeHistory := SSMOriginalCurrentLawSource.History a s Ω n I
abbrev WholeWord := List (SourceOperation Ω n)
abbrev WholeQuestion := CompleteQuestion Ω n I
abbrev WholeValue (question : WholeQuestion Ω n I) :=
  Option (CompleteValue a s Ω n I question)

def historyFirstFailure (history : WholeHistory a s Ω n I) : Option ℕ :=
  firstFailure a s Ω n I history.program history.original

def actualMetric (history : WholeHistory a s Ω n I) : Option MetricField :=
  (SSMOriginalCurrentLawSource.run a s Ω n I history.program history.original).map (fun x => currentMetric a s Ω n I (neutralToRaw a s Ω n I x.original))

def actualAnswers (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) (question : WholeQuestion Ω n I) :
    WholeValue a s Ω n I question :=
  (SSMOriginalCurrentLawSource.run a s Ω n I history.program history.original).map
    (fun endpoint => completeObserve a s Ω n I law endpoint question)

def actualCompleteOutput (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) :
    (question : Unit ⊕ WholeQuestion Ω n I) →
      ProfileValue (WholeValue a s Ω n I) (Option MetricField) question
  | .inl _ => actualMetric a s Ω n I history
  | .inr question => actualAnswers a s Ω n I law history question

def continuationEdge (before : WholeHistory a s Ω n I × Bool) (word : WholeWord Ω n)
    (after : WholeHistory a s Ω n I × Bool) : Prop :=
  after.1 = SSMOriginalCurrentLawSource.append a s Ω n I before.1 word ∧
    ∃ endpoint, SSMOriginalCurrentLawSource.run a s Ω n I (before.1.program ++ word) before.1.original = some endpoint

def task (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters) :
    OriginalMetricTask (WholeHistory a s Ω n I × Bool) (WholeHistory a s Ω n I)
      (WholeHistory a s Ω n I) (Option MetricField) Unit (WholeWord Ω n)
      (WholeQuestion Ω n I) (WholeValue a s Ω n I) Unit (Option MetricField)
      (WholeHistory a s Ω n I) (WholeWord Ω n → Option Nat) where
  act := Prod.fst
  ground := id
  descriptor := fun presentation => actualMetric a s Ω n I presentation.1
  descriptorMeaning := id
  answers := fun presentation => actualAnswers a s Ω n I law presentation.1
  qualification := fun original _ => SSMOriginalCurrentLawSource.historyGate a s Ω n I original
  originalAnswer := fun original question value =>
    value = actualCompleteOutput a s Ω n I law original question
  originalLocal := fun presentation => SSMOriginalCurrentLawSource.historyGate a s Ω n I presentation.1
  redescription := Eq
  redEdge := fun before _ after => before.1 = after.1
  contEdge := continuationEdge a s Ω n I
  redOriginalWarrant := fun before _ after => before.1 = after.1
  contOriginalWarrant := continuationEdge a s Ω n I
  context := id
  boundaryWork := fun original word => historyFirstFailure a s Ω n I
    (SSMOriginalCurrentLawSource.append a s Ω n I original word)

theorem actual_original_answer_determinate
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters) :
    DependentConservation.Determinate (task a s Ω n I law).originalAnswer := by
  intro original question left right one two
  exact one.trans two.symm

theorem actual_complete_profile_square
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (presentation : WholeHistory a s Ω n I × Bool) :
    completeOriginalProfile (task a s Ω n I law) presentation =
      actualCompleteOutput a s Ω n I law presentation.1 := by
  funext question
  cases question <;> rfl

theorem original_local_test_iff_history_gate
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (presentation : WholeHistory a s Ω n I × Bool) :
    originalLocalTest (task a s Ω n I law) presentation ↔
      SSMOriginalCurrentLawSource.historyGate a s Ω n I presentation.1 := by
  constructor
  · intro test
    obtain ⟨witness, actual⟩ := test.1
    exact actual
  · intro positive
    refine ⟨⟨(), positive⟩, ?_, positive, ?_⟩
    · intro question
      change completeOriginalProfile (task a s Ω n I law) presentation question =
        actualCompleteOutput a s Ω n I law presentation.1 question
      exact congrFun (actual_complete_profile_square a s Ω n I law presentation) question
    · intro next redescription
      exact ⟨(), (next, false), redescription, rfl⟩

theorem actual_continuation_preserves_history_gate
    (before after : WholeHistory a s Ω n I × Bool) (word : WholeWord Ω n)
    (positive : SSMOriginalCurrentLawSource.historyGate a s Ω n I before.1)
    (edge : continuationEdge a s Ω n I before word after) :
    SSMOriginalCurrentLawSource.historyGate a s Ω n I after.1 := by
  rw [edge.1]
  refine ⟨positive.1, ?_⟩
  exact (actual_no_failure_iff_endpoint a s Ω n I _ _).mpr edge.2

def actualRegion : Set (WholeHistory a s Ω n I × Bool) :=
  {presentation | SSMOriginalCurrentLawSource.historyGate a s Ω n I presentation.1}

theorem actual_region_is_original_sound
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters) :
    OriginalSoundRegion (originalLocalTest (task a s Ω n I law))
      (declaredOriginalEdge (task a s Ω n I law))
      (originalEdgeTest (task a s Ω n I law)) (actualRegion a s Ω n I) := by
  intro before positive
  refine ⟨(original_local_test_iff_history_gate a s Ω n I law before).mpr positive, ?_⟩
  intro tag after edge
  cases tag with
  | inl red =>
    change before.1 = after.1 at edge
    constructor
    · exact ⟨edge, edge.symm⟩
    · change SSMOriginalCurrentLawSource.historyGate a s Ω n I after.1
      rw [← edge]
      exact positive
  | inr word =>
    change continuationEdge a s Ω n I before word after at edge
    exact ⟨edge, actual_continuation_preserves_history_gate a s Ω n I before after word positive edge⟩

theorem canonical_safe_uses_exact_original_history_gate
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters) :
    canonicalSafeUses (task a s Ω n I law) = actualRegion a s Ω n I := by
  ext presentation
  constructor
  · intro safe
    exact (original_local_test_iff_history_gate a s Ω n I law presentation).mp
      (safe presentation Relation.ReflTransGen.refl).1
  · intro positive
    exact original_sound_region_is_safe _ _ _ _
      (actual_region_is_original_sound a s Ω n I law) presentation positive

theorem canonical_license_exact_original_metric_projection
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) (metric : Option MetricField) :
    constructedLicensing (task a s Ω n I law) history metric ↔
      SSMOriginalCurrentLawSource.historyGate a s Ω n I history ∧ metric = actualMetric a s Ω n I history := by
  rw [licensing_exact_original_safe_projection]
  constructor
  · rintro ⟨presentation, safe, original, value⟩
    have positive : SSMOriginalCurrentLawSource.historyGate a s Ω n I presentation.1 := by
      rw [canonical_safe_uses_exact_original_history_gate] at safe
      exact safe
    change presentation.1 = history at original
    change actualMetric a s Ω n I presentation.1 = metric at value
    rw [original] at positive value
    exact ⟨positive, value.symm⟩
  · rintro ⟨positive, value⟩
    refine ⟨(history, false), ?_, rfl, value.symm⟩
    rw [canonical_safe_uses_exact_original_history_gate]
    exact positive

theorem canonical_original_metric_L1_through_L5
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters) :
    FiveLicensingConclusions (task a s Ω n I law) :=
  canonical_original_use_construction_proves_L1_through_L5 _
    (actual_original_answer_determinate a s Ω n I law)

theorem failed_mixed_occurrence_has_no_metric_license
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) (index : Nat)
    (failed : historyFirstFailure a s Ω n I history = some index)
    (extra : WholeWord Ω n) (metric : Option MetricField) :
    ¬constructedLicensing (task a s Ω n I law) (SSMOriginalCurrentLawSource.append a s Ω n I history extra) metric := by
  intro license
  exact (actual_failed_occurrence_is_not_relicensed a s Ω n I history index failed extra).2
    ((canonical_license_exact_original_metric_projection a s Ω n I law _ metric).mp license).1

theorem actual_metric_retraction (history : WholeHistory a s Ω n I) :
    actualMetric a s Ω n I history =
      SSMOriginalReceivingNeutralMetricTask.actualMetric a s Ω n I
        (forgetHistory a s Ω n I history) := by
  unfold actualMetric SSMOriginalReceivingNeutralMetricTask.actualMetric
  unfold forgetHistory
  rw [actual_run_is_original_run]
  cases SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I
      history.program history.original.original <;> rfl

theorem actual_all_old_answers_retracted
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I)
    (question : SSMOriginalReceivingNeutralMetricTask.WholeQuestion Ω n I) :
    actualAnswers a s Ω n I law history (.original (.old question)) =
      SSMOriginalReceivingNeutralMetricTask.actualAnswers a s Ω n I law
        (forgetHistory a s Ω n I history) question :=
  actual_old_question_retraction a s Ω n I law history question

theorem canonical_current_law_license_is_conservative
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) (metric : Option MetricField) :
    constructedLicensing (task a s Ω n I law) history metric ↔
      constructedLicensing (SSMOriginalReceivingNeutralMetricTask.task a s Ω n I law)
        (forgetHistory a s Ω n I history) metric := by
  rw [canonical_license_exact_original_metric_projection,
    SSMOriginalReceivingNeutralMetricTask.canonical_license_exact_original_metric_projection,
    actual_history_gate_is_original_gate,actual_metric_retraction]

theorem licensed_current_law_metric_has_actual_endpoint
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) (metric : Option MetricField)
    (licensed : constructedLicensing (task a s Ω n I law) history metric) :
    ∃ endpoint, SSMOriginalCurrentLawSource.run a s Ω n I history.program history.original = some endpoint ∧
      metric = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I endpoint.original)) := by
  obtain ⟨positive,same⟩ := (canonical_license_exact_original_metric_projection a s Ω n I law history metric).mp licensed
  obtain ⟨endpoint,success⟩ := (actual_no_failure_iff_endpoint a s Ω n I _ _).mp positive.2
  refine ⟨endpoint,success,?_⟩
  rw [same,actualMetric,success]
  rfl

def preparedHistory (phases : EdgePhases I) (basis : OriginalFamilyBasis I)
    (massScale : {μ : ℝ // 0 < μ}) (point : CoordinatePoint) (inDomain : point ∈ Ω)
    (connection : AASCKleinGordon.StructuralSM.PhysicalOperative.FormedConnectionAt point)
    (higgs : AASCKleinGordon.StructuralSM.BosonicJet.FormedHiggsAt point) :
    WholeHistory a s Ω n I :=
  ⟨⟨preparedNeutralSource a s Ω n I phases basis massScale,point,inDomain,connection,higgs⟩,[]⟩

theorem actual_prepared_current_law_gate
    (phases : EdgePhases I) (basis : OriginalFamilyBasis I)
    (massScale : {μ : ℝ // 0 < μ}) (point : CoordinatePoint) (inDomain : point ∈ Ω)
    (connection : AASCKleinGordon.StructuralSM.PhysicalOperative.FormedConnectionAt point)
    (higgs : AASCKleinGordon.StructuralSM.BosonicJet.FormedHiggsAt point) :
    SSMOriginalCurrentLawSource.historyGate a s Ω n I
      (preparedHistory a s Ω n I phases basis massScale point inDomain connection higgs) := by
  change neutralSourceGate a s Ω n I (preparedNeutralSource a s Ω n I phases basis massScale) ∧
    (none : Option ℕ) = none
  exact ⟨prepared_neutral_source_gate a s Ω n I phases basis massScale,rfl⟩

theorem actual_prepared_current_law_is_canonically_licensed
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (phases : EdgePhases I) (basis : OriginalFamilyBasis I)
    (massScale : {μ : ℝ // 0 < μ}) (point : CoordinatePoint) (inDomain : point ∈ Ω)
    (connection : AASCKleinGordon.StructuralSM.PhysicalOperative.FormedConnectionAt point)
    (higgs : AASCKleinGordon.StructuralSM.BosonicJet.FormedHiggsAt point) :
    constructedLicensing (task a s Ω n I law)
      (preparedHistory a s Ω n I phases basis massScale point inDomain connection higgs)
      (actualMetric a s Ω n I
        (preparedHistory a s Ω n I phases basis massScale point inDomain connection higgs)) := by
  apply (canonical_license_exact_original_metric_projection a s Ω n I law _ _).mpr
  exact ⟨actual_prepared_current_law_gate a s Ω n I phases basis massScale point inDomain connection higgs,rfl⟩

end SSMOriginalCurrentLawCanonical
