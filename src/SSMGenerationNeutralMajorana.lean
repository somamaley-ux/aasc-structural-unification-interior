import SSMGenerationNeutralResponse

/-! A real symmetric law-only Majorana tensor for the exact neutral N, built by
the real positive square root. Its symmetry is proved, not inferred from complex
Hermiticity. Source Primitive generation Theorem4.2, PDF p.15. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def neutralResponseReal : Matrix I I ℝ :=
  Matrix.diagonal occurrenceNumber + Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

theorem neutralResponseReal_posDef : (neutralResponseReal (I := I)).PosDef := by
  apply Matrix.PosDef.add_posSemidef
  · exact Matrix.PosDef.diagonal (fun i => lt_of_lt_of_le zero_lt_one (occurrenceNumber_one_le i))
  · simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ))

theorem neutralResponseReal_complex :
    (neutralResponseReal (I := I)).map Complex.ofRealHom = neutralResponse := by
  ext i j
  by_cases h : i = j
  · subst j; simp [neutralResponseReal, neutralResponse, Matrix.vecMulVec_apply]
  · simp [neutralResponseReal, neutralResponse, Matrix.vecMulVec_apply, Matrix.diagonal, h]

noncomputable def neutralRealFactor : Matrix I I ℝ := CFC.sqrt neutralResponseReal

theorem neutralRealFactor_symmetric : (neutralRealFactor (I := I)).IsSymm := by
  have h := (CFC.sqrt_nonneg (neutralResponseReal (I := I))).isSelfAdjoint
  simpa only [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem neutralRealFactor_square :
    neutralRealFactor (I := I) * neutralRealFactor = neutralResponseReal :=
  CFC.sqrt_mul_sqrt_self _ (neutralResponseReal_posDef (I := I)).posSemidef.nonneg

noncomputable def neutralMajoranaFactor : Matrix I I ℂ := neutralRealFactor.map Complex.ofRealHom

theorem neutralMajoranaFactor_symmetric : (neutralMajoranaFactor (I := I)).IsSymm := by
  ext i j
  exact congrArg Complex.ofRealHom (congrArg (fun M : Matrix I I ℝ => M i j)
    (neutralRealFactor_symmetric (I := I)))

theorem neutralMajoranaFactor_star : star (neutralMajoranaFactor (I := I)) = neutralMajoranaFactor := by
  ext i j
  have h := congrArg (fun M : Matrix I I ℂ => M i j) (neutralMajoranaFactor_symmetric (I := I))
  simpa [neutralMajoranaFactor, Matrix.conjTranspose_apply] using h

theorem neutralMajoranaFactor_square :
    neutralMajoranaFactor (I := I) * neutralMajoranaFactor = neutralResponse := by
  rw [neutralMajoranaFactor, ← Matrix.map_mul, neutralRealFactor_square,
    neutralResponseReal_complex]

noncomputable def neutralMajoranaMass (μ : ℝ) : Matrix I I ℂ := (μ : ℂ) • neutralMajoranaFactor

theorem neutralMajoranaMass_response (μ : ℝ) :
    neutralMajoranaMass (I := I) μ * star (neutralMajoranaMass μ) =
      (μ ^ 2 : ℝ) • neutralResponse := by
  rw [neutralMajoranaMass, StarModule.star_smul, neutralMajoranaFactor_star,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, neutralMajoranaFactor_square]
  ext i j
  simp [pow_two, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]

noncomputable def neutralWeinbergTensor (μ v : ℝ) : Matrix I I ℂ :=
  ((2 : ℂ) / (v : ℂ) ^ 2) • neutralMajoranaMass μ

theorem neutralWeinbergTensor_symmetric (μ v : ℝ) :
    (neutralWeinbergTensor (I := I) μ v).IsSymm := by
  unfold neutralWeinbergTensor neutralMajoranaMass
  exact (neutralMajoranaFactor_symmetric (I := I)).smul _ |>.smul _

end AASCKleinGordon.StructuralSM.GenerationPacket
