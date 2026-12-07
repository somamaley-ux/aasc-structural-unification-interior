import SSMOriginalLicensedMixed224

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalReachedCurrent225

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace AASCMetricConstruction
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCMetricityLicensingConstruction AASCMetricityOriginalAssembly AASCMetricityOrderAudit
open AASCKleinGordon.CanonicalLicensing.SRIntegration AASC.KernelReference
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralBoundaryUse AASC.SMOriginalNeutralCanonicalCore
open AASC.SMOriginalNeutralReceipt AASC.SMOriginalNeutralField
open AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalLicensedMixed224 AASC.SMA5
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions SSMOriginalCurrentLawCanonical

variable {I : Type} [Fintype I] [DecidableEq I]
variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {O : Opens CoordinatePoint} {n : ℕ}
variable (a : Parameters) (s : ℝ)

/-- The original mixed program and registered currents use the very same reached
neutral source. The current licence is the canonical current-law licence. -/
theorem reached_currents_and_same_formed_program (entry : SourceEntry y owner)
    (law : LocalLaw.LocalLawParameters) (history : History a s O n I)
    (endpoint : SSMOriginalCurrentLawSource.Source a s O n I)
    (reached : run a s O n I history.program history.original = some endpoint)
    (gate : historyGate a s O n I history)
    (formed : entry.CopyDomain I endpoint.original.phases
      (fixedFamilyParameters a s O n I law endpoint.original))
    (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (C : HiggsConnectionJet) (E : ℝ) (positive : 0 < E) (i j : I) :
    let z := endpoint.original.phases
    let p := fixedFamilyParameters a s O n I law endpoint.original
    constructedLicensing (task a s O n I law) history (actualMetric a s O n I history) ∧
    actualAnswers a s O n I law history (.original (.fermionCurrent T)) =
      some (fermionEHCurrentDensity I endpoint.original.old.data.metric.val
        endpoint.original.old.data.metric.property endpoint.point T) ∧
    actualAnswers a s O n I law history (.original (.higgsCurrent C)) =
      some (sameEHHiggsCurrent a s O n I law endpoint C) ∧
    Nonempty (actualRoleLicence entry.inherited
      (typeRoleDatum z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p)
        (entry.chargedRequest I z p) (entry.extraRequest I z p))) ∧
    ∃ used : entry.ChargedDomain I z p,
      let boundary := canonicalBoundaryInput z p i j (commonLength (I := I) p E positive) E
      let program := mixedProgram z p (entry.chargedRequest I z p used) boundary
      Nonempty (programAuthority (sourceInventory z p)
        (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
        program ()) ∧
      evaluateProgram (sourceInventory z p) (out := SourceSort.family) program () =
        .inr (.scalar (fieldBoundaryTrace z p boundary)) := by
  dsimp only
  refine ⟨(canonical_license_exact_original_metric_projection a s O n I law history _).mpr
    ⟨gate, rfl⟩, ?_, ?_, ⟨receivedRoleLicence entry _ _ formed⟩, ?_⟩
  · unfold actualAnswers
    rw [reached]
    rfl
  · unfold actualAnswers
    rw [reached]
    rfl
  · exact formed_copy_mixed_program_realized _ _ entry formed E positive i j

/-- A physical prefix failure remains the first failure of a continued history,
and neither typed current can return a result at the absent endpoint. -/
theorem failed_current_prefix_retains_index_and_refusal
    (law : LocalLaw.LocalLawParameters) (history : History a s O n I)
    (index : ℕ) (failed : historyFirstFailure a s O n I history = some index)
    (extra : Word O n) (T : Matrix (FermionInternalIndex I) (FermionInternalIndex I) ℂ)
    (C : HiggsConnectionJet) (metric : Option MetricField) :
    let extended := append a s O n I history extra
    historyFirstFailure a s O n I extended = some index ∧
    actualAnswers a s O n I law extended (.original (.fermionCurrent T)) = none ∧
    actualAnswers a s O n I law extended (.original (.higgsCurrent C)) = none ∧
    ¬ constructedLicensing (task a s O n I law) extended metric := by
  intro extended
  have retained := (actual_failed_occurrence_is_not_relicensed a s O n I history index failed extra).1
  have indexed : historyFirstFailure a s O n I extended = some index := retained
  have absent : run a s O n I extended.program extended.original = none := by
    cases h : run a s O n I extended.program extended.original with
    | none => rfl
    | some endpoint =>
      have clean := (actual_no_failure_iff_endpoint a s O n I extended.program extended.original).mpr
        ⟨endpoint, h⟩
      change historyFirstFailure a s O n I extended = none at clean
      rw [indexed] at clean
      cases clean
  refine ⟨indexed, ?_, ?_, failed_mixed_occurrence_has_no_metric_license a s O n I law
    history index failed extra metric⟩
  · unfold actualAnswers
    rw [absent]
    rfl
  · unfold actualAnswers
    rw [absent]
    rfl

end AASC.SMOriginalReachedCurrent225



#check AASC.SMOriginalReachedCurrent225.reached_currents_and_same_formed_program
#print axioms AASC.SMOriginalReachedCurrent225.reached_currents_and_same_formed_program
#check AASC.SMOriginalReachedCurrent225.failed_current_prefix_retains_index_and_refusal
#print axioms AASC.SMOriginalReachedCurrent225.failed_current_prefix_retains_index_and_refusal
