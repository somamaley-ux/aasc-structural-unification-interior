import SSMSourceQualifiedUniformStabilizer

/-! The actual five-unitary action is received by the SAME six typed family
legs, with the neutral dual leg computed from the left lepton leg. This proves
matrix-repertoire action/composition squares; it is not a polynomial-field or
full original physical-source admission certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM Flavor MatrixGram GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

def actualFiveFamilyHom : FiveUnitaryCoefficientGroup I →* FamilyBasis I where
  toFun g := (originalFamilyBasisOfFive g).familyBasis
  map_one' := by
    funext s
    cases s <;> try rfl
    change dualBasisUnitary (1 : unitary (Mat I)) = 1
    rw [← linked_dual_is_original_family_dual, linkedDual_one]
  map_mul' g h := by
    funext s
    cases s <;> try rfl
    change dualBasisUnitary (g.2.1 * h.2.1) = dualBasisUnitary g.2.1 * dualBasisUnitary h.2.1
    rw [← linked_dual_is_original_family_dual, ← linked_dual_is_original_family_dual,
      ← linked_dual_is_original_family_dual, linkedDual_mul]

theorem actual_five_charged_arrow_squares (g : FiveUnitaryCoefficientGroup I)
    (Q : YukawaPair I) (L : SymmetricMajoranaSpace I) :
    (g.1 • Q).up = reexpressFamilyArrow (actualFiveFamilyHom g) .upRight .quarkLeft Q.up ∧
    (g.1 • Q).down = reexpressFamilyArrow (actualFiveFamilyHom g) .downRight .quarkLeft Q.down ∧
    (g.2 • L).val.charged =
      reexpressFamilyArrow (actualFiveFamilyHom g) .chargedRight .leptonLeft L.val.charged := by
  exact ⟨rfl, rfl, rfl⟩

theorem actual_five_neutral_arrow_square (g : FiveUnitaryCoefficientGroup I)
    (L : SymmetricMajoranaSpace I) :
    (g.2 • L).val.neutral =
      reexpressFamilyArrow (actualFiveFamilyHom g) .leptonLeft .leptonDual L.val.neutral := by
  change (linkedDual g.2.1 : Mat I) * L.val.neutral * star (g.2.1 : Mat I) =
    (dualBasisUnitary g.2.1 : Mat I) * L.val.neutral * star (g.2.1 : Mat I)
  rw [linked_dual_is_original_family_dual]

theorem actual_five_arrow_composition (g h : FiveUnitaryCoefficientGroup I)
    (s t : FamilySpace) (M : Mat I) :
    reexpressFamilyArrow (actualFiveFamilyHom (g * h)) s t M =
      reexpressFamilyArrow (actualFiveFamilyHom g) s t
        (reexpressFamilyArrow (actualFiveFamilyHom h) s t M) := by
  rw [actualFiveFamilyHom.map_mul]
  simp [reexpressFamilyArrow, StarMul.star_mul, mul_assoc]

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
