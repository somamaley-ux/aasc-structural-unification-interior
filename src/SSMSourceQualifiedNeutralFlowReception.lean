import SSMSourceQualifiedChargedRootReception

/-! The actual mass/Weinberg arrow derives RIGHT-Gram and full exponential
propagation transport. No propagation-compatibility conclusion is an input.
This is finite matrix source reception; no quantum/current admission claim.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open Matrix
open AASCKleinGordon.StructuralSM GenerationPacket
open scoped Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_mass_arrow_right_gram
    (U V : unitary (Matrix I I ℂ)) (M N : Matrix I I ℂ)
    (arrow : (V : Matrix I I ℂ) * M * star (U : Matrix I I ℂ) = N) :
    Flavor.conjugate U (star M * M) = star N * N := by
  have adjoint : (U : Matrix I I ℂ) * star M * star (V : Matrix I I ℂ) = star N := by
    simpa only [Matrix.star_mul, star_star, Matrix.mul_assoc] using congrArg star arrow
  simpa only [star_star] using actual_yukawa_arrow_left_gram U V (star M) (star N) adjoint

theorem actual_mass_arrow_transports_source_flow
    (U V : unitary (Matrix I I ℂ)) (M N : Matrix I I ℂ)
    (arrow : (V : Matrix I I ℂ) * M * star (U : Matrix I I ℂ) = N) (L E : ℝ) :
    Flavor.conjugate U (neutralMassSourceFlow M L E) = neutralMassSourceFlow N L E := by
  have grams := actual_mass_arrow_right_gram U V M N arrow
  unfold neutralMassSourceFlow
  rw [← grams]
  have harg : (L / (2 * E)) • ((-Complex.I) • Flavor.conjugate U (star M * M)) =
      (U : Matrix I I ℂ) * ((L / (2 * E)) • ((-Complex.I) • (star M * M))) *
        star (U : Matrix I I ℂ) := by
    simp [Flavor.conjugate]
  rw [harg]
  have hexp := NormedSpace.exp_units_conj (Unitary.toUnits U)
    ((L / (2 * E)) • ((-Complex.I) • (star M * M)))
  change NormedSpace.exp ((U : Matrix I I ℂ) * _ * star (U : Matrix I I ℂ)) = _ at hexp
  rw [hexp]
  rfl

theorem actual_original_weinberg_arrow_transports_propagation
    (F G : OriginalFamilyBasis I) (U V : unitary (Matrix I I ℂ))
    (μ v : ℝ) (vacuum : v ≠ 0)
    (arrow : (V : Matrix I I ℂ) * transformedWeinbergTensor F μ v *
      star (U : Matrix I I ℂ) = transformedWeinbergTensor G μ v) (L E : ℝ) :
    Flavor.conjugate U (neutralMassSourceFlow (transformedNeutralMass F μ) L E) =
      neutralMassSourceFlow (transformedNeutralMass G μ) L E := by
  apply actual_mass_arrow_transports_source_flow U V
  rw [← transformedWeinbergTensor_mass_receipt F μ v vacuum,
    ← transformedWeinbergTensor_mass_receipt G μ v vacuum]
  rw [mul_smul_comm, smul_mul_assoc, arrow]

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
