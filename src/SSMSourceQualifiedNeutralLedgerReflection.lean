import SSMSourceQualifiedNeutralContextReception

/-! Cross-source lifting on a FIXED original ledger. Literal native memory,
old apparatus record and the one positive neutral mass scale are cohort data.
Four literal coefficient equations for ONE actual five-unitary arrow derive
all original family uses, all enriched readers and every future partial
operation context. Neither complete-context equality nor a physical licensing
certificate is received. This is a sufficient fixed-cohort lifting theorem,
not a classification of arbitrary physical sources or extra retained fields.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASC.KernelReference
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket RetainedSource Stabilizer
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

theorem actual_four_coefficient_arrows_lift_fixed_original_ledger
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (g : FiveUnitaryCoefficientGroup I)
    (native : x.native = y.native) (old : x.old = y.old) (massScale : x.massScale = y.massScale)
    (up : reexpressFamilyArrow (actualFiveFamilyHom g) .upRight .quarkLeft
      (representedChargedParameters a s Ω n I x).up = (representedChargedParameters a s Ω n I y).up)
    (down : reexpressFamilyArrow (actualFiveFamilyHom g) .downRight .quarkLeft
      (representedChargedParameters a s Ω n I x).down = (representedChargedParameters a s Ω n I y).down)
    (charged : reexpressFamilyArrow (actualFiveFamilyHom g) .chargedRight .leptonLeft
      (representedChargedParameters a s Ω n I x).chargedLepton =
        (representedChargedParameters a s Ω n I y).chargedLepton)
    (weinberg : reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonDual
      (sourceWeinberg a s Ω n I law x) = sourceWeinberg a s Ω n I law y) :
    ∀ q, neutralCompleteObserve a s Ω n I law (changeNeutralBasis a s Ω n I g x) q =
      neutralCompleteObserve a s Ω n I law y q := by
  have parameters : fixedFamilyParameters a s Ω n I law x = fixedFamilyParameters a s Ω n I law y := by
    simp only [fixedFamilyParameters,massScale]
  have coefficient : representedChargedParameters a s Ω n I (changeNeutralBasis a s Ω n I g x) =
      representedChargedParameters a s Ω n I y := by
    have square := actual_changed_source_charged_squares a s Ω n I g x
    change ChargedSM.YukawaParameters.mk _ _ _ = ChargedSM.YukawaParameters.mk _ _ _
    congr 1
    · exact square.1.trans up
    · exact square.2.1.trans down
    · exact square.2.2.trans charged
  have raw : neutralToRaw a s Ω n I (changeNeutralBasis a s Ω n I g x) = neutralToRaw a s Ω n I y := by
    change RawDiagramSource.mk x.native x.old _ = RawDiagramSource.mk y.native y.old _
    rw [native,old,coefficient]
  have family : ∀ e,sourceFamilyUse a s Ω n I law (changeNeutralBasis a s Ω n I g x) e =
      sourceFamilyUse a s Ω n I law y e := by
    intro e
    rw [actual_changed_source_family_use_square]
    unfold sourceFamilyUse
    rw [← parameters]
    apply actual_coefficient_arrows_receive_whole_original_use x.phases y.phases
      (fixedFamilyParameters a s Ω n I law x) x.basis y.basis (originalFamilyBasisOfFive g)
    · exact up
    · exact down
    · exact charged
    · simpa only [fixedFamilyParameters,sourceWeinberg,massScale] using weinberg
  have kappa : sourceWeinberg a s Ω n I law (changeNeutralBasis a s Ω n I g x) =
      sourceWeinberg a s Ω n I law y := by
    rw [actual_changed_source_weinberg_square]
    exact weinberg
  have mass : sourceNeutralMass a s Ω n I (changeNeutralBasis a s Ω n I g x) =
      sourceNeutralMass a s Ω n I y := by
    rw [← actual_same_higgs_neutral_mass_receipt a s Ω n I law,
      ← actual_same_higgs_neutral_mass_receipt a s Ω n I law,kappa]
  apply actual_raw_and_initial_readers_receive_complete_context a s Ω n I law _ y raw
  intro q
  cases q with
  | base q =>
      change completeObserve a s Ω n I law (neutralToRaw a s Ω n I _) q =
        completeObserve a s Ω n I law (neutralToRaw a s Ω n I y) q
      rw [raw]
  | family e => exact family e
  | weinberg => exact kappa
  | mass => exact mass
  | parameters => exact parameters
  | propagation L E =>
      change (if 0<E then some (sourceNeutralFlow a s Ω n I _ L E) else none) =
        if 0<E then some (sourceNeutralFlow a s Ω n I y L E) else none
      simp only [sourceNeutralFlow,mass]

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
