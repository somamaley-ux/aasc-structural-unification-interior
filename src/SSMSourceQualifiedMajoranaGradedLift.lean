import SSMSourceQualifiedMajoranaOperatorCoordinates
import SSMSourceQualifiedGradingReconstruction

/-! Reverse recovery of the original three complex legs from retained grading
operators.  No simple spectrum or invertible coefficient is required. The
anti-dual relation and coefficient intertwining are separate subsequent steps;
the existence of a selected dual-compatible coefficient implementer is not
received as an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates

open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem actual_three_grades_reconstruct
    (U : unitary (Operator I))
    (hL : (U : Operator I) * leftProjection = leftProjection * (U : Operator I))
    (hD : (U : Operator I) * dualProjection = dualProjection * (U : Operator I)) :
    ∃ UL UD UE : unitary (Matrix I I ℂ),
      (U : Operator I) = fromBlocks UL 0 0 (fromBlocks UD 0 0 UE) := by
  let UL := Grading.recoverFirst U hL
  let R := Grading.recoverSecond U hL
  have first : (U : Operator I) = fromBlocks (UL : Matrix I I ℂ) 0 0
      (R : Matrix (I ⊕ I) (I ⊕ I) ℂ) := Grading.actual_block_unitary_reconstruction U hL
  have inner : (R : Matrix (I ⊕ I) (I ⊕ I) ℂ) * Grading.firstProjection =
      Grading.firstProjection * (R : Matrix (I ⊕ I) (I ⊕ I) ℂ) := by
    have hd := hD
    rw [first] at hd
    have blocks := congrArg Matrix.toBlocks₂₂ hd
    simpa only [dualProjection, fromBlocks_multiply, toBlocks_fromBlocks₂₂,
      Matrix.zero_mul, Matrix.mul_zero, zero_add] using blocks
  let UD := Grading.recoverFirst R inner
  let UE := Grading.recoverSecond R inner
  refine ⟨UL,UD,UE,?_⟩
  rw [first]
  change fromBlocks (UL : Matrix I I ℂ) 0 0 (R : Matrix (I ⊕ I) (I ⊕ I) ℂ) = _
  rw [Grading.actual_block_unitary_reconstruction R inner]

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
