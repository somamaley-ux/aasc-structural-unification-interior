import SSMSourceQualifiedFiveUnitaryStabilizer
import SSMGenerationPacketInvertibility
import SSMGenerationLinkedNeutralBasis

/-! Occupation of the explicit stabilizer stratum by the actual uniform
charged/neutral family, for every finite nonempty occurrence type and every
phase assignment. The scalar and sign conclusions are not input fields.
The SAME five transformations are mapped to the original declared family basis,
including its computed dual leg. Original physical-source admission remains
separate from these actual finite coefficient and receiving squares. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

def uniformChargedNeutralPacket (z : EdgePhases I) (μ : ℝ) : ChargedNeutralPacket I where
  quark := uniformDiracPair z
  lepton := ⟨⟨leptonYukawa, neutralMajoranaMass μ⟩,
    (neutralMajoranaFactor_symmetric (I := I)).smul (μ : ℂ)⟩

theorem uniform_quark_stabilizer [Nonempty I] (z : EdgePhases I) (g : FlavorGroup I) :
    g • uniformDiracPair z = uniformDiracPair z ↔
      ∃ phase : unitary ℂ, g = quarkCommonPhase phase := by
  apply simple_linked_full_rank_quark_stabilizer (uniformDiracPair z)
    (fun i => (upEigenvalue i : ℂ))
  · intro i j h
    exact upEigenvalue_injective (Complex.ofReal_injective h)
  · exact upYukawa_receipt
  · intro i j hij
    change (uniformChargedFactor z * star (uniformChargedFactor z)) i j ≠ 0
    rw [uniformChargedFactor_receipt]
    exact uniformChargedResponse_off_ne_zero z hij
  · exact upYukawa_isUnit
  · exact uniformChargedFactor_isUnit z

theorem uniform_neutral_source_gram_off_ne_zero (μ : ℝ) (positive : 0 < μ)
    {i j : I} (different : i ≠ j) :
    (star (neutralMajoranaMass (I := I) μ) * neutralMajoranaMass (I := I) μ : Mat I) i j ≠ 0 := by
  rw [neutralMajoranaMass_right_response]
  have off : neutralResponse (I := I) i j = 1 := by
    simp [neutralResponse, Matrix.diagonal, different, Matrix.vecMulVec_apply]
  simp only [Matrix.smul_apply, off, Complex.real_smul, mul_one]
  exact_mod_cast pow_ne_zero 2 (ne_of_gt positive)

theorem uniform_neutral_mass_nonzero [Nonempty I] (μ : ℝ) (positive : 0 < μ) :
    neutralMajoranaMass (I := I) μ ≠ 0 := by
  apply smul_ne_zero
  · exact_mod_cast ne_of_gt positive
  · exact (neutralMajoranaFactor_isUnit (I := I)).ne_zero

theorem uniform_five_unitary_stabilizer [Nonempty I]
    (z : EdgePhases I) (μ : ℝ) (positive : 0 < μ) (g : FiveUnitaryCoefficientGroup I) :
    g • uniformChargedNeutralPacket z μ = uniformChargedNeutralPacket z μ ↔
      ∃ quarkPhase leptonPhase : unitary ℂ,
        g = (quarkCommonPhase quarkPhase, (scalarPhase leptonPhase, scalarPhase leptonPhase)) ∧
          (leptonPhase : ℂ) ^ 2 = 1 := by
  apply five_unitary_simple_linked_stabilizer (uniformChargedNeutralPacket z μ)
    (fun i => (upEigenvalue i : ℂ)) (fun i => (leptonEigenvalue i : ℂ))
  · intro i j h
    exact upEigenvalue_injective (Complex.ofReal_injective h)
  · intro i j h
    exact leptonEigenvalue_injective (Complex.ofReal_injective h)
  · exact upYukawa_receipt
  · exact leptonYukawa_receipt
  · intro i j hij
    change (uniformChargedFactor z * star (uniformChargedFactor z)) i j ≠ 0
    rw [uniformChargedFactor_receipt]
    exact uniformChargedResponse_off_ne_zero z hij
  · intro i j hij
    exact uniform_neutral_source_gram_off_ne_zero μ positive hij
  · exact upYukawa_isUnit
  · exact uniformChargedFactor_isUnit z
  · exact leptonYukawa_isUnit
  · exact uniform_neutral_mass_nonzero μ positive

def originalFamilyBasisOfFive (g : FiveUnitaryCoefficientGroup I) : OriginalFamilyBasis I where
  quarkLeft := g.1.1
  upRight := g.1.2.1
  downRight := g.1.2.2
  leptonLeft := g.2.1
  chargedRight := g.2.2

theorem linked_dual_is_original_family_dual (U : unitary (Mat I)) :
    linkedDual U = dualBasisUnitary U := by
  apply Subtype.ext
  rfl

theorem same_five_original_neutral_mass_square (g : FiveUnitaryCoefficientGroup I) (μ : ℝ) :
    neutralCongruence g.2.1 (neutralMajoranaMass μ) =
      transformedNeutralMass (originalFamilyBasisOfFive g) μ := by
  unfold neutralCongruence transformedNeutralMass reexpressFamilyArrow
  simp only [originalFamilyBasisOfFive, OriginalFamilyBasis.familyBasis,
    linked_dual_is_original_family_dual]

theorem same_five_original_weinberg_square (g : FiveUnitaryCoefficientGroup I) (μ v : ℝ) :
    neutralCongruence g.2.1 (neutralWeinbergTensor μ v) =
      transformedWeinbergTensor (originalFamilyBasisOfFive g) μ v := by
  unfold neutralCongruence transformedWeinbergTensor reexpressFamilyArrow
  simp only [originalFamilyBasisOfFive, OriginalFamilyBasis.familyBasis,
    linked_dual_is_original_family_dual]

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
