import SSMRealIntertwinerPencil
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The real polar factor is constructed from an actual invertible real
intertwiner. Transpose compatibility implies its positive Gram factor commutes
with every original operator; the resulting orthogonal matrix still intertwines. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RealImplementation
open Matrix
open scoped MatrixOrder
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem nonsingular_inverse_commutes (S A : Matrix n n ℝ)
    (hs : IsUnit S.det) (commutes : S * A = A * S) : S⁻¹ * A = A * S⁻¹ := by
  calc
    S⁻¹ * A = S⁻¹ * A * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hs, mul_one]
    _ = S⁻¹ * (A * S) * S⁻¹ := by noncomm_ring
    _ = S⁻¹ * (S * A) * S⁻¹ := by rw [← commutes]
    _ = (S⁻¹ * S) * A * S⁻¹ := by noncomm_ring
    _ = A * S⁻¹ := by rw [Matrix.nonsing_inv_mul S hs, one_mul]

theorem real_polar_intertwiner {ι : Type v} (A B : ι → Matrix n n ℝ)
    (M : Matrix n n ℝ) (nonsingular : M.det ≠ 0)
    (intertwines : ∀ i, M * A i = B i * M)
    (transpose_intertwines : ∀ i, M * (A i)ᵀ = (B i)ᵀ * M) :
    ∃ O : Matrix n n ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ i, O * A i = B i * O := by
  classical
  let C := Mᵀ * M
  have hc : 0 ≤ C := by
    exact (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  have hcUnit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (by
    simpa only [C, Matrix.det_mul, Matrix.det_transpose] using
      (isUnit_iff_ne_zero.mpr (mul_ne_zero nonsingular nonsingular)))
  let S := CFC.sqrt C
  have hsSquare : S * S = C := CFC.sqrt_mul_sqrt_self C hc
  have hsUnit : IsUnit S := (CFC.isUnit_sqrt_iff C hc).mpr hcUnit
  have hsDet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hsUnit
  have hsTranspose : Sᵀ = S := by
    exact (CFC.sqrt_nonneg C).posSemidef.isHermitian
  have hcCommute (i : ι) : C * A i = A i * C := by
    have ht : A i * Mᵀ = Mᵀ * B i := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (transpose_intertwines i)
    calc
      C * A i = Mᵀ * (M * A i) := by dsimp [C]; noncomm_ring
      _ = Mᵀ * (B i * M) := by rw [intertwines i]
      _ = (Mᵀ * B i) * M := (mul_assoc _ _ _).symm
      _ = A i * C := by rw [← ht]; dsimp [C]; noncomm_ring
  have hsCommute (i : ι) : S * A i = A i * S := by
    exact (Commute.cfcₙ_nnreal (show Commute C (A i) from hcCommute i) NNReal.sqrt).eq
  have hinv (i : ι) : S⁻¹ * A i = A i * S⁻¹ :=
    nonsingular_inverse_commutes S (A i) hsDet (hsCommute i)
  let O := M * S⁻¹
  have horthogonal : Oᵀ * O = 1 := by
    change (M * S⁻¹)ᵀ * (M * S⁻¹) = 1
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hsTranspose]
    calc
      S⁻¹ * Mᵀ * (M * S⁻¹) = S⁻¹ * C * S⁻¹ := by dsimp [C]; noncomm_ring
      _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hsSquare]; noncomm_ring
      _ = 1 := by rw [Matrix.nonsing_inv_mul S hsDet, Matrix.mul_nonsing_inv S hsDet, one_mul]
  refine ⟨O, horthogonal, mul_eq_one_comm.mp horthogonal, ?_⟩
  intro i
  change (M * S⁻¹) * A i = B i * (M * S⁻¹)
  calc
    (M * S⁻¹) * A i = M * (S⁻¹ * A i) := mul_assoc _ _ _
    _ = M * (A i * S⁻¹) := by rw [hinv i]
    _ = (M * A i) * S⁻¹ := (mul_assoc _ _ _).symm
    _ = B i * (M * S⁻¹) := by rw [intertwines i, mul_assoc]

end AASCKleinGordon.StructuralSM.RealImplementation
