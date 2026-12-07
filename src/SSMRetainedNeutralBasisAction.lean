import SSMRetainedNeutralReceiver
import SSMSourceQualifiedDeclaredActionSquares

/-! The actual five-unitary group acts on the enriched source by changing its
one retained linked family basis. Phases, neutral mass scale and the actual
old/native apparatus records are retained. This proves coordinate action and
matrix-use covariance; physical admissibility of every such arrow and the
same-field polynomial receiving map are distinct conclusions. -/

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket
open SourceQualified.Stabilizer
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

def basisFive (F : OriginalFamilyBasis I) : FiveUnitaryCoefficientGroup I :=
  ((F.quarkLeft,F.upRight,F.downRight),(F.leptonLeft,F.chargedRight))

theorem basis_five_roundtrip (F : OriginalFamilyBasis I) :
    originalFamilyBasisOfFive (basisFive I F) = F := by cases F; rfl

theorem five_basis_roundtrip (g : FiveUnitaryCoefficientGroup I) :
    basisFive I (originalFamilyBasisOfFive g) = g := rfl

theorem actual_five_hom_is_retained_basis (F : OriginalFamilyBasis I) :
    actualFiveFamilyHom (basisFive I F) = F.familyBasis := by
  change (originalFamilyBasisOfFive (basisFive I F)).familyBasis = _
  rw [basis_five_roundtrip]

def changeNeutralBasis (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I) :
    NeutralSource a s Ω n I :=
  {x with basis := originalFamilyBasisOfFive (g*basisFive I x.basis)}

theorem change_neutral_basis_one (x : NeutralSource a s Ω n I) :
    changeNeutralBasis a s Ω n I 1 x = x := by
  simp only [changeNeutralBasis,one_mul,basis_five_roundtrip]

theorem change_neutral_basis_composition (g h : FiveUnitaryCoefficientGroup I)
    (x : NeutralSource a s Ω n I) :
    changeNeutralBasis a s Ω n I (g*h) x =
      changeNeutralBasis a s Ω n I g (changeNeutralBasis a s Ω n I h x) := by
  simp only [changeNeutralBasis,five_basis_roundtrip,mul_assoc]

theorem reexpress_family_result_composition (g h : FiveUnitaryCoefficientGroup I)
    (value : FamilyResult I) :
    reexpressFamilyResult (actualFiveFamilyHom (g*h)) value =
      reexpressFamilyResult (actualFiveFamilyHom g)
        (reexpressFamilyResult (actualFiveFamilyHom h) value) := by
  cases value with
  | error failure => rfl
  | ok value =>
      cases value with
      | scalar value => rfl
      | arrow source target M =>
          exact congrArg (fun N => Except.ok (FamilyValue.arrow source target N))
            (actual_five_arrow_composition g h source target M)

theorem actual_changed_source_family_use_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I)
    (expression : OriginalFamilyUse I) :
    sourceFamilyUse a s Ω n I law (changeNeutralBasis a s Ω n I g x) expression =
      reexpressFamilyResult (actualFiveFamilyHom g) (sourceFamilyUse a s Ω n I law x expression) := by
  unfold sourceFamilyUse
  rw [original_family_coordinate_covariance,original_family_coordinate_covariance]
  change reexpressFamilyResult (actualFiveFamilyHom (g*basisFive I x.basis)) _ =
    reexpressFamilyResult (actualFiveFamilyHom g) (reexpressFamilyResult x.basis.familyBasis _)
  rw [reexpress_family_result_composition,actual_five_hom_is_retained_basis]
  rfl

theorem actual_changed_source_weinberg_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I) :
    sourceWeinberg a s Ω n I law (changeNeutralBasis a s Ω n I g x) =
      reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonDual
        (sourceWeinberg a s Ω n I law x) := by
  change reexpressFamilyArrow (actualFiveFamilyHom (g*basisFive I x.basis)) _ _ _ =
    reexpressFamilyArrow (actualFiveFamilyHom g) _ _
      (reexpressFamilyArrow x.basis.familyBasis _ _ _)
  rw [actual_five_arrow_composition,actual_five_hom_is_retained_basis]
  rfl

theorem actual_changed_source_charged_squares (g : FiveUnitaryCoefficientGroup I)
    (x : NeutralSource a s Ω n I) :
    (representedChargedParameters a s Ω n I (changeNeutralBasis a s Ω n I g x)).up =
      reexpressFamilyArrow (actualFiveFamilyHom g) .upRight .quarkLeft
        (representedChargedParameters a s Ω n I x).up ∧
    (representedChargedParameters a s Ω n I (changeNeutralBasis a s Ω n I g x)).down =
      reexpressFamilyArrow (actualFiveFamilyHom g) .downRight .quarkLeft
        (representedChargedParameters a s Ω n I x).down ∧
    (representedChargedParameters a s Ω n I (changeNeutralBasis a s Ω n I g x)).chargedLepton =
      reexpressFamilyArrow (actualFiveFamilyHom g) .chargedRight .leptonLeft
        (representedChargedParameters a s Ω n I x).chargedLepton := by
  refine ⟨?_,?_,?_⟩
  all_goals
    change reexpressFamilyArrow (actualFiveFamilyHom (g*basisFive I x.basis)) _ _ _ =
      reexpressFamilyArrow (actualFiveFamilyHom g) _ _
        (reexpressFamilyArrow x.basis.familyBasis _ _ _)
    rw [actual_five_arrow_composition,actual_five_hom_is_retained_basis]
  all_goals rfl

theorem actual_changed_source_propagation_square (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I)
    (L E : ℝ) (energy : 0 < E) :
    sourceNeutralFlow a s Ω n I (changeNeutralBasis a s Ω n I g x) L E =
      reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonLeft
        (sourceNeutralFlow a s Ω n I x L E) := by
  have square := actual_changed_source_family_use_square a s Ω n I law g x
    (.generator (.propagation L E))
  rw [actual_right_gram_propagation_receiving_square a s Ω n I law _ L E energy,
    actual_right_gram_propagation_receiving_square a s Ω n I law _ L E energy] at square
  simpa [reexpressFamilyResult,reexpressFamilyValue] using square

theorem actual_changed_source_operation_square (g : FiveUnitaryCoefficientGroup I)
    (op : SourceOperation Ω n) (x : NeutralSource a s Ω n I) :
    neutralExecute a s Ω n I op (changeNeutralBasis a s Ω n I g x) =
      (neutralExecute a s Ω n I op x).map (changeNeutralBasis a s Ω n I g) := by
  cases op with
  | old operation =>
      simp only [neutralExecute,execute,neutralToRaw,changeNeutralBasis]
      cases networkOperation a s Ω n operation x.old <;> rfl
  | native word =>
      by_cases admitted : NativeUseGate a x.native ∧ NativeGuard a x.native word
      · simp [neutralExecute,execute,neutralToRaw,changeNeutralBasis,admitted]
      · simp [neutralExecute,execute,neutralToRaw,changeNeutralBasis,admitted]
  | varyMetric K =>
      by_cases admitted : x.old.data.metric.val + K ∈ wickOriginalMetricNeighborhood Ω
      · simp [neutralExecute,execute,neutralToRaw,changeNeutralBasis,admitted]
      · simp [neutralExecute,execute,neutralToRaw,changeNeutralBasis,admitted]

theorem actual_changed_source_failure_reflected (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x : NeutralSource a s Ω n I)
    (expression : OriginalFamilyUse I) (failure : FamilyFailure) :
    sourceFamilyUse a s Ω n I law (changeNeutralBasis a s Ω n I g x) expression = .error failure ↔
      sourceFamilyUse a s Ω n I law x expression = .error failure := by
  rw [actual_changed_source_family_use_square]
  cases sourceFamilyUse a s Ω n I law x expression <;> simp [reexpressFamilyResult]

theorem actual_changed_source_gate (g : FiveUnitaryCoefficientGroup I)
    (x : NeutralSource a s Ω n I) :
    neutralSourceGate a s Ω n I (changeNeutralBasis a s Ω n I g x) ↔
      neutralSourceGate a s Ω n I x := Iff.rfl

end AASCKleinGordon.StructuralSM.RetainedSource
