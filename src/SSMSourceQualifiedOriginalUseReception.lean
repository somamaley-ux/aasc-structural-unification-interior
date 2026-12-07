import SSMSourceQualifiedOriginalGeneratorReception

/-! Actual all-use reception. The structural induction lemma is internal
composition machinery; the external coefficient theorem derives its generator
squares from the FOUR literal coefficient equations, including roots, phase
words and propagation. No complete-compatibility predicate is an input there.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open Matrix
open AASCKleinGordon.StructuralSM GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_original_use_induction
    (z w : EdgePhases I) (p : OriginalFamilyParameters) (F G H : OriginalFamilyBasis I)
    (generators : ∀ g, reexpressFamilyResult H.familyBasis
      (evalOriginalFamilyUseInBasis z p F.familyBasis (.generator g)) =
      evalOriginalFamilyUseInBasis w p G.familyBasis (.generator g))
    (expression : OriginalFamilyUse I) :
    reexpressFamilyResult H.familyBasis
      (evalOriginalFamilyUseInBasis z p F.familyBasis expression) =
      evalOriginalFamilyUseInBasis w p G.familyBasis expression := by
  induction expression with
  | generator g => exact generators g
  | compose left right ihLeft ihRight =>
    change reexpressFamilyResult H.familyBasis
      (match evalOriginalFamilyUseInBasis z p F.familyBasis left with
        | .error failure => .error failure
        | .ok l => match evalOriginalFamilyUseInBasis z p F.familyBasis right with
          | .error failure => .error failure
          | .ok r => composeFamilyValues l r) =
      (match evalOriginalFamilyUseInBasis w p G.familyBasis left with
        | .error failure => .error failure
        | .ok l => match evalOriginalFamilyUseInBasis w p G.familyBasis right with
          | .error failure => .error failure
          | .ok r => composeFamilyValues l r)
    rw [← ihLeft, ← ihRight]
    cases hl : evalOriginalFamilyUseInBasis z p F.familyBasis left with
    | error failure => rfl
    | ok l =>
      cases hr : evalOriginalFamilyUseInBasis z p F.familyBasis right with
      | error failure => rfl
      | ok r => exact (reexpressFamilyValue_compose H.familyBasis l r).symm
  | adjoint body ih =>
    change reexpressFamilyResult H.familyBasis
      (match evalOriginalFamilyUseInBasis z p F.familyBasis body with
        | .error failure => .error failure
        | .ok value => .ok (adjointFamilyValue value)) =
      (match evalOriginalFamilyUseInBasis w p G.familyBasis body with
        | .error failure => .error failure
        | .ok value => .ok (adjointFamilyValue value))
    rw [← ih]
    cases hv : evalOriginalFamilyUseInBasis z p F.familyBasis body with
    | error failure => rfl
    | ok value => exact congrArg Except.ok (reexpressFamilyValue_adjoint H.familyBasis value).symm
  | trace body ih =>
    change reexpressFamilyResult H.familyBasis
      (match evalOriginalFamilyUseInBasis z p F.familyBasis body with
        | .error failure => .error failure
        | .ok value => traceFamilyValue value) =
      (match evalOriginalFamilyUseInBasis w p G.familyBasis body with
        | .error failure => .error failure
        | .ok value => traceFamilyValue value)
    rw [← ih]
    cases hv : evalOriginalFamilyUseInBasis z p F.familyBasis body with
    | error failure => rfl
    | ok value => exact (reexpressFamilyValue_trace H.familyBasis value).symm
  | inverse body ih =>
    change reexpressFamilyResult H.familyBasis
      (match evalOriginalFamilyUseInBasis z p F.familyBasis body with
        | .error failure => .error failure
        | .ok value => inverseFamilyValue value) =
      (match evalOriginalFamilyUseInBasis w p G.familyBasis body with
        | .error failure => .error failure
        | .ok value => inverseFamilyValue value)
    rw [← ih]
    cases hv : evalOriginalFamilyUseInBasis z p F.familyBasis body with
    | error failure => rfl
    | ok value => exact (reexpressFamilyValue_inverse H.familyBasis value).symm

theorem actual_coefficient_arrows_receive_whole_original_use
    (z w : EdgePhases I) (p : OriginalFamilyParameters) (F G H : OriginalFamilyBasis I)
    (up : reexpressFamilyArrow H.familyBasis .upRight .quarkLeft
      (reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (down : reexpressFamilyArrow H.familyBasis .downRight .quarkLeft
      (reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z)) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w))
    (charged : reexpressFamilyArrow H.familyBasis .chargedRight .leptonLeft
      (reexpressFamilyArrow F.familyBasis .chargedRight .leptonLeft leptonYukawa) =
      reexpressFamilyArrow G.familyBasis .chargedRight .leptonLeft leptonYukawa)
    (weinberg : reexpressFamilyArrow H.familyBasis .leptonLeft .leptonDual
      (transformedWeinbergTensor F p.massScale p.vacuum) =
      transformedWeinbergTensor G p.massScale p.vacuum)
    (expression : OriginalFamilyUse I) :
    reexpressFamilyResult H.familyBasis
      (evalOriginalFamilyUseInBasis z p F.familyBasis expression) =
      evalOriginalFamilyUseInBasis w p G.familyBasis expression :=
  actual_original_use_induction z w p F G H
    (actual_coefficient_arrows_receive_every_original_generator z w p F G H up down charged weinberg)
    expression

theorem actual_coefficient_arrows_preserve_original_use_failure
    (z w : EdgePhases I) (p : OriginalFamilyParameters) (F G H : OriginalFamilyBasis I)
    (up : reexpressFamilyArrow H.familyBasis .upRight .quarkLeft
      (reexpressFamilyArrow F.familyBasis .upRight .quarkLeft upYukawa) =
      reexpressFamilyArrow G.familyBasis .upRight .quarkLeft upYukawa)
    (down : reexpressFamilyArrow H.familyBasis .downRight .quarkLeft
      (reexpressFamilyArrow F.familyBasis .downRight .quarkLeft (uniformChargedFactor z)) =
      reexpressFamilyArrow G.familyBasis .downRight .quarkLeft (uniformChargedFactor w))
    (charged : reexpressFamilyArrow H.familyBasis .chargedRight .leptonLeft
      (reexpressFamilyArrow F.familyBasis .chargedRight .leptonLeft leptonYukawa) =
      reexpressFamilyArrow G.familyBasis .chargedRight .leptonLeft leptonYukawa)
    (weinberg : reexpressFamilyArrow H.familyBasis .leptonLeft .leptonDual
      (transformedWeinbergTensor F p.massScale p.vacuum) =
      transformedWeinbergTensor G p.massScale p.vacuum)
    (expression : OriginalFamilyUse I) (failure : FamilyFailure) :
    evalOriginalFamilyUseInBasis w p G.familyBasis expression = .error failure ↔
      evalOriginalFamilyUseInBasis z p F.familyBasis expression = .error failure := by
  rw [← actual_coefficient_arrows_receive_whole_original_use z w p F G H
    up down charged weinberg expression]
  cases h : evalOriginalFamilyUseInBasis z p F.familyBasis expression with
  | error f => simp [reexpressFamilyResult]
  | ok value => cases value <;> simp [reexpressFamilyResult,reexpressFamilyValue]

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
