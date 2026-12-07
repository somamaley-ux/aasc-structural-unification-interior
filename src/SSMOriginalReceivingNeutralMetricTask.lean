import SSMOriginalReceivingNeutralHistories
import MetricityOriginalUseAssembly

/-!
Canonical OriginalMetricTask on the ACTUAL enriched neutral mixed history.
All family, Weinberg, mass, fixed-parameter and guarded propagation questions
are read from the actual neutral endpoint before licensing is derived. Old network,
native and metric operations all occur in its original word/first failure.
Failed histories receive Option.none metric/readouts, not a fabricated field.
Continuation edges are the actual partial run graph before safety/licensing;
initially unsound raw sources still have raw successful edges in this relation.
The safe region and license are derived from original computed historyGate.
No original-order metric-minimum or preferred physical metric is introduced.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace SSMOriginalReceivingNeutralMetricTask

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCMetricConstruction
open SSMOriginalReceivingNeutralHistories
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASCMetricityOrderAudit
open AASC.KernelReference

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

abbrev WholeHistory := NeutralHistory a s Ω n I
abbrev WholeWord := List (SourceOperation Ω n)
abbrev WholeQuestion := SRContextQuery (NeutralQuestion Ω n I) (SourceOperation Ω n)
abbrev WholeValue (question : WholeQuestion Ω n I) :=
  Option (srContextValue (Op := SourceOperation Ω n) (NeutralValue a s Ω n I) question)

def actualMetric (history : WholeHistory a s Ω n I) : Option MetricField :=
  (neutralRun a s Ω n I history.program history.original).map (fun x => currentMetric a s Ω n I (neutralToRaw a s Ω n I x))

def actualAnswers (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) (question : WholeQuestion Ω n I) :
    WholeValue a s Ω n I question :=
  (neutralRun a s Ω n I history.program history.original).map
    (fun endpoint => neutralCompleteObserve a s Ω n I law endpoint question)

def actualCompleteOutput (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (history : WholeHistory a s Ω n I) :
    (question : Unit ⊕ WholeQuestion Ω n I) →
      ProfileValue (WholeValue a s Ω n I) (Option MetricField) question
  | .inl _ => actualMetric a s Ω n I history
  | .inr question => actualAnswers a s Ω n I law history question

def continuationEdge (before : WholeHistory a s Ω n I × Bool) (word : WholeWord Ω n)
    (after : WholeHistory a s Ω n I × Bool) : Prop :=
  after.1 = SSMOriginalReceivingNeutralHistories.append a s Ω n I before.1 word ∧
    ∃ endpoint, neutralRun a s Ω n I (before.1.program ++ word) before.1.original = some endpoint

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
  qualification := fun original _ => enrichedGate a s Ω n I original
  originalAnswer := fun original question value =>
    value = actualCompleteOutput a s Ω n I law original question
  originalLocal := fun presentation => enrichedGate a s Ω n I presentation.1
  redescription := Eq
  redEdge := fun before _ after => before.1 = after.1
  contEdge := continuationEdge a s Ω n I
  redOriginalWarrant := fun before _ after => before.1 = after.1
  contOriginalWarrant := continuationEdge a s Ω n I
  context := id
  boundaryWork := fun original word => enrichedFirstFailure a s Ω n I
    (SSMOriginalReceivingNeutralHistories.append a s Ω n I original word)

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
      enrichedGate a s Ω n I presentation.1 := by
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
    (positive : enrichedGate a s Ω n I before.1)
    (edge : continuationEdge a s Ω n I before word after) :
    enrichedGate a s Ω n I after.1 := by
  rw [edge.1]
  refine ⟨positive.1, ?_⟩
  exact (neutral_no_failure_iff_actual_endpoint a s Ω n I _ _).mpr edge.2

def actualRegion : Set (WholeHistory a s Ω n I × Bool) :=
  {presentation | enrichedGate a s Ω n I presentation.1}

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
    · change enrichedGate a s Ω n I after.1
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
      enrichedGate a s Ω n I history ∧ metric = actualMetric a s Ω n I history := by
  rw [licensing_exact_original_safe_projection]
  constructor
  · rintro ⟨presentation, safe, original, value⟩
    have positive : enrichedGate a s Ω n I presentation.1 := by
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
    (failed : enrichedFirstFailure a s Ω n I history = some index)
    (extra : WholeWord Ω n) (metric : Option MetricField) :
    ¬constructedLicensing (task a s Ω n I law) (SSMOriginalReceivingNeutralHistories.append a s Ω n I history extra) metric := by
  intro license
  exact (actual_enriched_failure_never_repaired a s Ω n I history index failed extra).2
    ((canonical_license_exact_original_metric_projection a s Ω n I law _ metric).mp license).1

end SSMOriginalReceivingNeutralMetricTask
