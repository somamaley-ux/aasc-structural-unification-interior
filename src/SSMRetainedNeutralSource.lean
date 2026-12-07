import SSMRetainedPreparedSource
import SSMGenerationLinkedNeutralBasis
import SSMGenerationChargedReceiver

/-! Joint charged/neutral source operands use one alphabet and one linked
five-unitary basis. The fixed family vacuum is constructed from the actual
law's Higgs vacuum, so an unrelated neutral vacuum cannot be supplied. The
mass scale is declared raw positive branch data, not a standing certificate.
Physical admission and the same-L,H Weinberg field map remain separate duties. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open GenerationPacket
open SSMOriginalSourceRawPreparation
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

structure NeutralSource (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint)
    (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  native : History
  old : NetworkSource a s Ω n
  phases : EdgePhases I
  basis : OriginalFamilyBasis I
  massScale : {μ : ℝ // 0 < μ}

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def fixedFamilyParameters (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : OriginalFamilyParameters :=
  ⟨x.massScale.val,law.higgsV,x.massScale.property,law.higgsV_pos⟩

theorem neutral_vacuum_is_same_actual_higgs (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : (fixedFamilyParameters a s Ω n I law x).vacuum = law.higgsV := rfl

def representedChargedParameters (x : NeutralSource a s Ω n I) : ChargedSM.YukawaParameters I :=
  { up := reexpressFamilyArrow x.basis.familyBasis .upRight .quarkLeft upYukawa
    down := reexpressFamilyArrow x.basis.familyBasis .downRight .quarkLeft (uniformChargedFactor x.phases)
    chargedLepton := reexpressFamilyArrow x.basis.familyBasis .chargedRight .leptonLeft leptonYukawa }

def neutralToRaw (x : NeutralSource a s Ω n I) : RawDiagramSource a s Ω n I :=
  ⟨x.native,x.old,representedChargedParameters a s Ω n I x⟩

def sourceWeinberg (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I) : Matrix I I ℂ :=
  transformedWeinbergTensor x.basis x.massScale.val law.higgsV

def sourceNeutralMass (x : NeutralSource a s Ω n I) : Matrix I I ℂ :=
  transformedNeutralMass x.basis x.massScale.val

def sourceNeutralFlow (x : NeutralSource a s Ω n I) (L E : ℝ) : Matrix I I ℂ :=
  neutralMassSourceFlow (sourceNeutralMass a s Ω n I x) L E

def sourceFamilyUse (law : LocalLaw.LocalLawParameters) (x : NeutralSource a s Ω n I)
    (expression : OriginalFamilyUse I) : FamilyResult I :=
  evalOriginalFamilyUseInBasis x.phases (fixedFamilyParameters a s Ω n I law x) x.basis.familyBasis expression

theorem actual_same_higgs_neutral_mass_receipt (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    (((law.higgsV : ℂ)^2)/2) • sourceWeinberg a s Ω n I law x = sourceNeutralMass a s Ω n I x :=
  transformedWeinbergTensor_mass_receipt x.basis x.massScale.val law.higgsV (ne_of_gt law.higgsV_pos)

theorem actual_same_source_weinberg_symmetric (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) : (sourceWeinberg a s Ω n I law x).IsSymm :=
  transformedWeinbergTensor_symmetric x.basis x.massScale.val law.higgsV

theorem actual_same_source_weinberg_receiving_square (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) :
    sourceFamilyUse a s Ω n I law x (.generator .weinberg) =
      .ok (.arrow .leptonLeft .leptonDual (sourceWeinberg a s Ω n I law x)) :=
  original_generator_weinberg_receiving_square x.phases (fixedFamilyParameters a s Ω n I law x) x.basis

theorem actual_right_gram_propagation_receiving_square (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (L E : ℝ) (energy : 0 < E) :
    sourceFamilyUse a s Ω n I law x (.generator (.propagation L E)) =
      .ok (.arrow .leptonLeft .leptonLeft (sourceNeutralFlow a s Ω n I x L E)) :=
  original_generator_propagation_receiving_square x.phases
    (fixedFamilyParameters a s Ω n I law x) x.basis L E energy

theorem all_same_source_leaves_keep_fixed_parameters (law : LocalLaw.LocalLawParameters)
    (x : NeutralSource a s Ω n I) (expression : OriginalFamilyUse I) :
    ∀ g ∈ familyUseGenerators (originalUseFamily (fixedFamilyParameters a s Ω n I law x) expression),
      familyGeneratorParameters (fixedFamilyParameters a s Ω n I law x) g :=
  originalUse_all_leaves_same_parameters (fixedFamilyParameters a s Ω n I law x) expression

end AASCKleinGordon.StructuralSM.RetainedSource
