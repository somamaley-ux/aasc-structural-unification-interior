import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-! Actual fixed grading projectors recover block-unitary arrows.  These
projectors must occur in the source's retained operator tuple; they are not
conditions imposed on a preselected coefficient implementer. -/

namespace AASCKleinGordon.StructuralSM.SourceQualified.Grading

open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def firstProjection : Matrix (I ⊕ J) (I ⊕ J) ℂ := fromBlocks 1 0 0 0

omit [DecidableEq J] in
theorem commutes_firstProjection_blocks (U : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (h : U * firstProjection = firstProjection * U) :
    U.toBlocks₁₂ = 0 ∧ U.toBlocks₂₁ = 0 := by
  have h' := h
  rw [← fromBlocks_toBlocks U] at h'
  simp only [firstProjection, fromBlocks_multiply, mul_one, one_mul, mul_zero,
    zero_mul, add_zero] at h'
  constructor
  · have ht := congrArg Matrix.toBlocks₁₂ h'
    simpa using ht.symm
  · have ht := congrArg Matrix.toBlocks₂₁ h'
    simpa using ht

omit [DecidableEq J] in
theorem commutes_firstProjection_diagonal (U : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (h : U * firstProjection = firstProjection * U) :
    U = fromBlocks U.toBlocks₁₁ 0 0 U.toBlocks₂₂ := by
  have blocks := commutes_firstProjection_blocks U h
  have reconstruction := fromBlocks_toBlocks U
  rw [blocks.1, blocks.2] at reconstruction
  exact reconstruction.symm

theorem actual_diagonal_unitary_blocks
    (U : unitary (Matrix (I ⊕ J) (I ⊕ J) ℂ))
    (h : (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) * firstProjection =
      firstProjection * (U : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    (star (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁ *
      (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁ = 1 ∧
     (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁ *
      star (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁ = 1) ∧
    (star (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₂₂ *
      (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₂₂ = 1 ∧
     (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₂₂ *
      star (U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₂₂ = 1) := by
  have diagonal := commutes_firstProjection_diagonal (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) h
  have left := U.prop.1
  have right := U.prop.2
  rw [diagonal] at left right
  simp only [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    conjTranspose_zero, fromBlocks_multiply] at left right
  have one11 : (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have one22 : (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₂₂ = 1 := by
    ext i j
    simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  constructor
  · constructor
    · simpa only [toBlocks_fromBlocks₁₁, one11, Matrix.star_eq_conjTranspose,
        Matrix.mul_zero, Matrix.zero_mul, add_zero] using congrArg Matrix.toBlocks₁₁ left
    · simpa only [toBlocks_fromBlocks₁₁, one11, Matrix.star_eq_conjTranspose,
        Matrix.mul_zero, Matrix.zero_mul, add_zero] using congrArg Matrix.toBlocks₁₁ right
  · constructor
    · simpa only [toBlocks_fromBlocks₂₂, one22, Matrix.star_eq_conjTranspose,
        Matrix.mul_zero, Matrix.zero_mul, zero_add] using congrArg Matrix.toBlocks₂₂ left
    · simpa only [toBlocks_fromBlocks₂₂, one22, Matrix.star_eq_conjTranspose,
        Matrix.mul_zero, Matrix.zero_mul, zero_add] using congrArg Matrix.toBlocks₂₂ right

/-- Both output unitaries are extracted from the SAME actual implementer. -/
def recoverFirst (U : unitary (Matrix (I ⊕ J) (I ⊕ J) ℂ))
    (h : (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) * firstProjection =
      firstProjection * (U : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    unitary (Matrix I I ℂ) :=
  ⟨(U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁,
    (actual_diagonal_unitary_blocks U h).1⟩

def recoverSecond (U : unitary (Matrix (I ⊕ J) (I ⊕ J) ℂ))
    (h : (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) * firstProjection =
      firstProjection * (U : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    unitary (Matrix J J ℂ) :=
  ⟨(U : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₂₂,
    (actual_diagonal_unitary_blocks U h).2⟩

theorem actual_block_unitary_reconstruction
    (U : unitary (Matrix (I ⊕ J) (I ⊕ J) ℂ))
    (h : (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) * firstProjection =
      firstProjection * (U : Matrix (I ⊕ J) (I ⊕ J) ℂ)) :
    (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) =
      fromBlocks (recoverFirst U h : Matrix I I ℂ) 0 0 (recoverSecond U h : Matrix J J ℂ) :=
  commutes_firstProjection_diagonal (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) h

end AASCKleinGordon.StructuralSM.SourceQualified.Grading
