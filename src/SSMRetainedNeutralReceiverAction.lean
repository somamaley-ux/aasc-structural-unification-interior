import SSMRetainedNeutralBasisAction
import SSMSourceQualifiedRetainedChargedReceiver

/-! The same actual five-unitary change descends through the ENRICHED complete
future-context quotient. Old apparatus, native memory, charged coefficients,
fixed family parameters, Weinberg/mass and guarded propagation readouts are
simultaneous restrictions of this one action. No desired descent or physical
source-compatibility certificate is supplied. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASC.KernelReference
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket SourceQualified.Stabilizer
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

theorem neutral_basis_raw_action_square (g : FiveUnitaryCoefficientGroup I)
    (x : NeutralSource a s Ω n I) :
    neutralToRaw a s Ω n I (changeNeutralBasis a s Ω n I g x) =
      rawFiveAction a s Ω n g (neutralToRaw a s Ω n I x) := by
  have squares := actual_changed_source_charged_squares a s Ω n I g x
  have coeff : representedChargedParameters a s Ω n I (changeNeutralBasis a s Ω n I g x) =
      chargedFiveAct g (representedChargedParameters a s Ω n I x) := by
    change ChargedSM.YukawaParameters.mk _ _ _ = ChargedSM.YukawaParameters.mk _ _ _
    congr 1
    · exact squares.1
    · exact squares.2.1
    · exact squares.2.2
  change RawDiagramSource.mk x.native x.old _ = RawDiagramSource.mk x.native x.old _
  rw [coeff]
  rfl

theorem actual_changed_source_mass_square (g : FiveUnitaryCoefficientGroup I)
    (x : NeutralSource a s Ω n I) :
    sourceNeutralMass a s Ω n I (changeNeutralBasis a s Ω n I g x) =
      reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonDual
        (sourceNeutralMass a s Ω n I x) := by
  change reexpressFamilyArrow (actualFiveFamilyHom (g*basisFive I x.basis)) _ _ _ =
    reexpressFamilyArrow (actualFiveFamilyHom g) _ _
      (reexpressFamilyArrow x.basis.familyBasis _ _ _)
  rw [actual_five_arrow_composition,actual_five_hom_is_retained_basis]
  rfl

theorem actual_basis_change_preserves_full_neutral_context_relation
    (law : LocalLaw.LocalLawParameters) (g : FiveUnitaryCoefficientGroup I)
    (x y : NeutralSource a s Ω n I)
    (same : ∀ q,neutralCompleteObserve a s Ω n I law x q = neutralCompleteObserve a s Ω n I law y q) :
    ∀ q,neutralCompleteObserve a s Ω n I law (changeNeutralBasis a s Ω n I g x) q =
      neutralCompleteObserve a s Ω n I law (changeNeutralBasis a s Ω n I g y) q := by
  intro context
  induction context generalizing x y with
  | original question =>
      cases question with
      | base q =>
          change completeObserve a s Ω n I law (neutralToRaw a s Ω n I (changeNeutralBasis a s Ω n I g x)) q =
            completeObserve a s Ω n I law (neutralToRaw a s Ω n I (changeNeutralBasis a s Ω n I g y)) q
          rw [neutral_basis_raw_action_square,neutral_basis_raw_action_square]
          exact actual_five_lift_preserves_complete_context_relation a s Ω n law g _ _
            (fun question => same (.original (.base question))) q
      | family expression =>
          change sourceFamilyUse a s Ω n I law (changeNeutralBasis a s Ω n I g x) expression =
            sourceFamilyUse a s Ω n I law (changeNeutralBasis a s Ω n I g y) expression
          rw [actual_changed_source_family_use_square,actual_changed_source_family_use_square]
          exact congrArg (reexpressFamilyResult (actualFiveFamilyHom g)) (same (.original (.family expression)))
      | weinberg =>
          change sourceWeinberg a s Ω n I law (changeNeutralBasis a s Ω n I g x) =
            sourceWeinberg a s Ω n I law (changeNeutralBasis a s Ω n I g y)
          rw [actual_changed_source_weinberg_square,actual_changed_source_weinberg_square]
          exact congrArg (reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonDual)
            (same (.original .weinberg))
      | mass =>
          change sourceNeutralMass a s Ω n I (changeNeutralBasis a s Ω n I g x) =
            sourceNeutralMass a s Ω n I (changeNeutralBasis a s Ω n I g y)
          rw [actual_changed_source_mass_square,actual_changed_source_mass_square]
          exact congrArg (reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonDual)
            (same (.original .mass))
      | parameters => exact same (.original .parameters)
      | propagation L E =>
          by_cases energy : 0 < E
          · change (if 0 < E then some (sourceNeutralFlow a s Ω n I (changeNeutralBasis a s Ω n I g x) L E) else none) =
              if 0 < E then some (sourceNeutralFlow a s Ω n I (changeNeutralBasis a s Ω n I g y) L E) else none
            rw [if_pos energy,if_pos energy,
              actual_changed_source_propagation_square a s Ω n I law g x L E energy,
              actual_changed_source_propagation_square a s Ω n I law g y L E energy]
            have old := same (.original (.propagation L E))
            have flow : sourceNeutralFlow a s Ω n I x L E = sourceNeutralFlow a s Ω n I y L E :=
              Option.some.inj (by simpa only [neutralCompleteObserve,srCompleteOriginalContextObserve,
                neutralObserve,if_pos energy] using old)
            rw [flow]
          · simp [neutralCompleteObserve,srCompleteOriginalContextObserve,neutralObserve,energy]
  | domain op =>
      change (neutralExecute a s Ω n I op (changeNeutralBasis a s Ω n I g x)).isSome =
        (neutralExecute a s Ω n I op (changeNeutralBasis a s Ω n I g y)).isSome
      rw [actual_changed_source_operation_square,actual_changed_source_operation_square]
      simpa only [Option.isSome_map] using same (.domain op)
  | after op context ih =>
      change (neutralExecute a s Ω n I op (changeNeutralBasis a s Ω n I g x)).map
        (fun r => neutralCompleteObserve a s Ω n I law r context) =
        (neutralExecute a s Ω n I op (changeNeutralBasis a s Ω n I g y)).map
          (fun r => neutralCompleteObserve a s Ω n I law r context)
      rw [actual_changed_source_operation_square,actual_changed_source_operation_square]
      simp only [Option.map_map,Function.comp_def]
      cases hx : neutralExecute a s Ω n I op x with
      | none =>
          cases hy : neutralExecute a s Ω n I op y with
          | none => rfl
          | some y' =>
              have domains := same (.domain op)
              simp [neutralCompleteObserve,srCompleteOriginalContextObserve,hx,hy] at domains
      | some x' =>
          cases hy : neutralExecute a s Ω n I op y with
          | none =>
              have domains := same (.domain op)
              simp [neutralCompleteObserve,srCompleteOriginalContextObserve,hx,hy] at domains
          | some y' =>
              simp only [Option.map_some]
              apply congrArg some
              apply ih
              intro q
              have continued := same (.after op q)
              exact Option.some.inj (by
                simpa only [neutralCompleteObserve,srCompleteOriginalContextObserve,hx,hy,Option.map_some]
                  using continued)

def neutralReceiverFiveAction (law : LocalLaw.LocalLawParameters) (g : FiveUnitaryCoefficientGroup I) :
    NeutralReceiver a s Ω n I law → NeutralReceiver a s Ω n I law :=
  Quotient.map (changeNeutralBasis a s Ω n I g)
    (actual_basis_change_preserves_full_neutral_context_relation a s Ω n I law g)

theorem actual_neutral_five_receiver_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I) :
    neutralReceiverFiveAction a s Ω n I law g (neutralPresent a s Ω n I law x) =
      neutralPresent a s Ω n I law (changeNeutralBasis a s Ω n I g x) := rfl

theorem actual_neutral_five_receiver_identity (law : LocalLaw.LocalLawParameters)
    (r : NeutralReceiver a s Ω n I law) : neutralReceiverFiveAction a s Ω n I law 1 r = r := by
  induction r using Quotient.inductionOn with
  | h x =>
      change neutralPresent a s Ω n I law (changeNeutralBasis a s Ω n I 1 x) = neutralPresent a s Ω n I law x
      rw [change_neutral_basis_one]

theorem actual_neutral_five_receiver_composition (law : LocalLaw.LocalLawParameters)
    (g h : FiveUnitaryCoefficientGroup I) (r : NeutralReceiver a s Ω n I law) :
    neutralReceiverFiveAction a s Ω n I law (g*h) r =
      neutralReceiverFiveAction a s Ω n I law g (neutralReceiverFiveAction a s Ω n I law h r) := by
  induction r using Quotient.inductionOn with
  | h x =>
      change neutralPresent a s Ω n I law (changeNeutralBasis a s Ω n I (g*h) x) =
        neutralPresent a s Ω n I law (changeNeutralBasis a s Ω n I g (changeNeutralBasis a s Ω n I h x))
      rw [change_neutral_basis_composition]

theorem actual_neutral_five_receiver_raw_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (r : NeutralReceiver a s Ω n I law) :
    receiverRaw a s Ω n I law (neutralReceiverFiveAction a s Ω n I law g r) =
      receiverFiveAction a s Ω n law g (receiverRaw a s Ω n I law r) := by
  induction r using Quotient.inductionOn with
  | h x =>
      change present a s Ω n I law (neutralToRaw a s Ω n I (changeNeutralBasis a s Ω n I g x)) =
        present a s Ω n I law (rawFiveAction a s Ω n g (neutralToRaw a s Ω n I x))
      rw [neutral_basis_raw_action_square]

end AASCKleinGordon.StructuralSM.RetainedSource
