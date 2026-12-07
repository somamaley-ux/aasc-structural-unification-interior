import SSMSourceQualifiedUniformStabilizer

/-! The actual Weinberg coefficient target, with its nonzero fixed vacuum-scale
conversion retained explicitly. Equality of these coefficient packets is not
asserted to recover the separate mass/vacuum operands of the original source. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram GenerationPacket
variable {I : Type*} [Fintype I] [DecidableEq I]

def uniformWeinbergPacket (z : EdgePhases I) (μ v : ℝ) : ChargedNeutralPacket I where
  quark := uniformDiracPair z
  lepton := ⟨⟨leptonYukawa, neutralWeinbergTensor μ v⟩, neutralWeinbergTensor_symmetric μ v⟩

theorem weinberg_conversion_nonzero (v : ℝ) (nonzero : v ≠ 0) :
    (2 : ℂ) / (v : ℂ) ^ 2 ≠ 0 := by
  apply div_ne_zero (by norm_num)
  apply pow_ne_zero
  exact_mod_cast nonzero

theorem uniform_weinberg_source_gram_off_ne_zero (μ v : ℝ)
    (positiveMass : 0 < μ) (nonzeroVacuum : v ≠ 0) {i j : I} (different : i ≠ j) :
    (star (neutralWeinbergTensor (I := I) μ v) *
      neutralWeinbergTensor (I := I) μ v : Mat I) i j ≠ 0 := by
  unfold neutralWeinbergTensor
  rw [StarModule.star_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.smul_apply]
  apply smul_ne_zero
  · exact star_ne_zero.mpr (weinberg_conversion_nonzero v nonzeroVacuum)
  · apply smul_ne_zero (weinberg_conversion_nonzero v nonzeroVacuum)
    exact uniform_neutral_source_gram_off_ne_zero μ positiveMass different

theorem uniform_weinberg_nonzero [Nonempty I] (μ v : ℝ)
    (positiveMass : 0 < μ) (nonzeroVacuum : v ≠ 0) :
    neutralWeinbergTensor (I := I) μ v ≠ 0 :=
  smul_ne_zero (weinberg_conversion_nonzero v nonzeroVacuum)
    (uniform_neutral_mass_nonzero μ positiveMass)

theorem uniform_weinberg_five_unitary_stabilizer [Nonempty I]
    (z : EdgePhases I) (μ v : ℝ) (positiveMass : 0 < μ) (nonzeroVacuum : v ≠ 0)
    (g : FiveUnitaryCoefficientGroup I) :
    g • uniformWeinbergPacket z μ v = uniformWeinbergPacket z μ v ↔
      ∃ quarkPhase leptonPhase : unitary ℂ,
        g = (quarkCommonPhase quarkPhase, (scalarPhase leptonPhase, scalarPhase leptonPhase)) ∧
          (leptonPhase : ℂ) ^ 2 = 1 := by
  apply five_unitary_simple_linked_stabilizer (uniformWeinbergPacket z μ v)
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
    exact uniform_weinberg_source_gram_off_ne_zero μ v positiveMass nonzeroVacuum hij
  · exact upYukawa_isUnit
  · exact uniformChargedFactor_isUnit z
  · exact leptonYukawa_isUnit
  · exact uniform_weinberg_nonzero μ v positiveMass nonzeroVacuum

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
