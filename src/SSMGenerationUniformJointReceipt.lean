import SSMGenerationBoundaryReceipt
import SSMGenerationNeutralMajorana
import SSMGenerationPhaseClassReception
import SSMGenerationPhaseRealization
import SSMGenerationDiagonalSpectrum

/-! An actual all-finite charged/neutral matrix packet, not a premise called
`JointAdequacy`. Its components are constructed from an arbitrary phase assignment
and positive source-domain parameters. Original Kernel admission, physical tensor
reception, generated partial-use histories and four-role occupancy remain distinct. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def upYukawa : Matrix I I ℂ := Matrix.diagonal (fun i => (occurrenceNumber i : ℂ))
noncomputable def leptonYukawa : Matrix I I ℂ :=
  Matrix.diagonal (fun i => ((2 * occurrenceNumber i - 1 : ℝ) : ℂ))

theorem upYukawa_receipt : upYukawa (I := I) * star upYukawa = upResponse := by
  change Matrix.diagonal _ * (Matrix.diagonal _)ᴴ = upResponse
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j; simp [upResponse, upEigenvalue, pow_two]
  · simp [upResponse, Matrix.diagonal, h]

theorem leptonYukawa_receipt : leptonYukawa (I := I) * star leptonYukawa = leptonResponse := by
  change Matrix.diagonal _ * (Matrix.diagonal _)ᴴ = leptonResponse
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j; simp [leptonResponse, leptonEigenvalue, pow_two]
  · simp [leptonResponse, Matrix.diagonal, h]

theorem neutralWeinbergTensor_mass_receipt (μ v : ℝ) (hv : v ≠ 0) :
    (((v : ℂ) ^ 2) / 2) • neutralWeinbergTensor (I := I) μ v = neutralMajoranaMass μ := by
  unfold neutralWeinbergTensor
  rw [smul_smul]
  have hc : (((v : ℂ) ^ 2) / 2) * ((2 : ℂ) / (v : ℂ) ^ 2) = 1 := by
    have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    field_simp
  rw [hc, one_smul]

/-- Source Theorem4.2's uniform positive-Hermitian matrix constituents and common
neutral boundary transfer, with actual Yukawa/Weinberg factors. This conclusion
does not include a claimed inherited gauge/weak source license or a role count. -/
theorem uniform_joint_matrix_receipt (z : EdgePhases I) (μ v E : ℝ)
    (hμ : 0 < μ) (hv : 0 < v) (hE : 0 < E) :
    ∃ Yu Yd Ye K : Matrix I I ℂ,
      Yu * star Yu = upResponse ∧
      Yd * star Yd = uniformChargedResponse z ∧
      Ye * star Ye = leptonResponse ∧
      (upResponse (I := I)).PosDef ∧
      (uniformChargedResponse z).PosDef ∧
      (leptonResponse (I := I)).PosDef ∧
      Function.Injective (realDiagonal_hermitian (upEigenvalue (I := I))).eigenvalues ∧
      Function.Injective (realDiagonal_hermitian (leptonEigenvalue (I := I))).eigenvalues ∧
      Function.Injective (phaseResponse_isHermitian z (separatedDiagonal (I := I))).eigenvalues ∧
      K.IsSymm ∧
      (((v : ℂ) ^ 2) / 2) • K = neutralMajoranaMass μ ∧
      (neutralResponse (I := I)).PosDef ∧
      Function.Injective (neutralResponse_posDef (I := I)).isHermitian.eigenvalues ∧
      (∃ L : ℝ, 0 < L ∧ ∀ i j : I, i ≠ j →
        0 < neutralTransferProbability (boundaryTime μ L E) i j) := by
  exact ⟨upYukawa, uniformChargedFactor z, leptonYukawa, neutralWeinbergTensor μ v,
    upYukawa_receipt, uniformChargedFactor_receipt z, leptonYukawa_receipt,
    upResponse_posDef, uniformChargedResponse_posDef z, leptonResponse_posDef,
    upResponse_simpleSpectrum, leptonResponse_simpleSpectrum,
    uniformChargedResponse_simpleSpectrum z, neutralWeinbergTensor_symmetric μ v,
    neutralWeinbergTensor_mass_receipt μ v (ne_of_gt hv), neutralResponse_posDef,
    neutralResponse_simpleSpectrum, neutralBoundary_positive_transfer μ E hμ hE⟩

end AASCKleinGordon.StructuralSM.GenerationPacket
