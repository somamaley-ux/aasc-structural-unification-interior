import SSMOriginalRadialAction201

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalRadialBoundary202

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.OperationalSR AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.RetainedSource
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCMetricityOriginalAssembly AASCMetricityLicensingConstruction AASC.KernelReference
open AASC.SMOriginalRadialContext197 AASC.SMOriginalRadialMetric199

attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (U : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

theorem reached_radial_stage4_preparation_and_reference
    (κ Λ : ℝ) (coupling : κ ≠ 0)
    (law : LocalLaw.LocalLawParameters) (x : SameEHSource a s U n I)
    (gate : neutralSourceGate a s U n I x.original)
    (u : CoordinatePoint → ℝ) (regular : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (word : List (SourceOperation U n)) (y : RawDiagramSource a s U n I)
    (reached : runWord a s U n I word (neutralToRaw a s U n I x.original) = some y)
    (i : Fin (n+1)) (q : RegisteredQuestion (KGFamilyQuestion a U (kgOriginalObject a))) :
    let start := radialHistory a s U n I law x u regular τ
    let history := SSMOriginalCurrentLawSource.append a s U n I start word
    let sound := (run_word_preserves_source_gate a s U n I word _ y gate reached).2
    let network := presentLicensedNetwork a s U n y.old sound
    let joint := licensedNetworkToOld a s U n network i
    let eh := licensedSRMetric a s U κ Λ coupling joint
    constructedLicensing (SSMOriginalCurrentLawCanonical.task a s U n I law) history
        (some (currentMetric a s U n I y)) ∧
      licensedJointSRSource a s U joint = networkRawJoint a s U n y.old i ∧
      licensedSRScalar a s U joint = y.old.data.scalar ∧
      restrictedEHMetric a s U (licensedEHResponse a s U eh) = currentMetric a s U n I y ∧
      (licensedReadout a s U eh []).answer (.inr (mapRegisteredQuestion kgFamilyQuestionInChart q)) =
        (licensedScalarReference a s U (scalarBaseObject a) y.old.data.scalar
          (mapRegisteredQuestion kgNROldQuestion q)).map Sum.inr := by
  intro start history sound network joint eh
  have stage4 := kernel_faithful_operational_sr a s κ Λ coupling
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (radial_mixed_metric_licence_exact a s U n I law x gate u regular τ word _).mpr
      ⟨y, reached, rfl⟩
  · exact stage4.receipt_licensed_network_old_actual_raw_source_square U n y.old sound i
  · exact (stage4.receipt_licensed_network_old_preparations_square U n network i).1
  · exact stage4.receipt_licensed_network_same_metric_operand U n network i κ Λ coupling
  · exact stage4.receipt_licensed_network_complete_registered_reference U n network i κ Λ coupling q

theorem radial_stage4_boundary_work_exact
    (law : LocalLaw.LocalLawParameters) (x : SameEHSource a s U n I)
    (u : CoordinatePoint → ℝ) (regular : DifferentiableAt ℝ u x.point) (τ : ℝ)
    (before extra : List (SourceOperation U n)) :
    let start := radialHistory a s U n I law x u regular τ
    let history := SSMOriginalCurrentLawSource.append a s U n I start before
    (SSMOriginalCurrentLawCanonical.task a s U n I law).boundaryWork history extra =
      sourceFirstFailure a s U n I (before ++ extra) (neutralToRaw a s U n I x.original) :=
  (original_mixed_run_and_first_failure a s U n I (before ++ extra)
    (radialHistory a s U n I law x u regular τ).original).2

end AASC.SMOriginalRadialBoundary202

#check AASC.SMOriginalRadialBoundary202.reached_radial_stage4_preparation_and_reference
#print axioms AASC.SMOriginalRadialBoundary202.reached_radial_stage4_preparation_and_reference
#check AASC.SMOriginalRadialBoundary202.radial_stage4_boundary_work_exact
#print axioms AASC.SMOriginalRadialBoundary202.radial_stage4_boundary_work_exact
