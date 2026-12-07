import SSMSourceQualifiedMajoranaRealPacket

/-! Actual forward operator transport for the same linked Majorana action.
No classification or compatibility certificate is an input: all fixed-grade,
anti-dual and coefficient squares are derived from the explicit block arrow.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates

open Matrix
open AASCKleinGordon.StructuralSM SourceQualified.Stabilizer SourceQualified.Realification
variable {I : Type*} [Fintype I] [DecidableEq I]

def hermitianCompletion {L R : Type*} (X : Matrix L R ℂ) : Matrix (L ⊕ R) (L ⊕ R) ℂ :=
  fromBlocks 0 X X.conjTranspose 0

theorem actual_completion_covariance
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (UL : unitary (Matrix L L ℂ)) (UR : unitary (Matrix R R ℂ)) (X : Matrix L R ℂ) :
    (blockUnitary UL UR : Matrix (L ⊕ R) (L ⊕ R) ℂ) * hermitianCompletion X *
      star (blockUnitary UL UR : Matrix (L ⊕ R) (L ⊕ R) ℂ) =
    hermitianCompletion ((UL : Matrix L L ℂ) * X * star (UR : Matrix R R ℂ)) := by
  simp only [blockUnitary, hermitianCompletion, star_fromBlocks, fromBlocks_multiply,
    conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  congr 1
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem actual_charged_row_covariance (g : MajoranaGroup I) (Y : Matrix I I ℂ) :
    (g.1 : Matrix I I ℂ) * chargedRow Y *
      star (blockUnitary (linkedDual g.1) g.2 : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
    chargedRow ((g.1 : Matrix I I ℂ) * Y * star (g.2 : Matrix I I ℂ)) := by
  simp only [chargedRow, blockUnitary, star_fromBlocks, mul_fromCols, fromCols_mul_fromBlocks,
    conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

theorem actual_neutral_row_covariance (g : MajoranaGroup I) (K : Matrix I I ℂ) :
    (g.1 : Matrix I I ℂ) * neutralRow K *
      star (blockUnitary (linkedDual g.1) g.2 : Matrix (I ⊕ I) (I ⊕ I) ℂ) =
    neutralRow (neutralCongruence g.1 K) := by
  simp only [neutralRow, neutralCongruence, blockUnitary, star_fromBlocks,
    mul_fromCols, fromCols_mul_fromBlocks, conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.star_mul, star_star]
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem actual_charged_operator_covariance (g : MajoranaGroup I) (Y : MajoranaPair I) :
    (linkedOperatorUnitary g : Operator I) * chargedOperator Y.charged *
      star (linkedOperatorUnitary g : Operator I) = chargedOperator (majoranaAct g Y).charged := by
  change (blockUnitary g.1 (blockUnitary (linkedDual g.1) g.2) : Operator I) *
      hermitianCompletion (chargedRow Y.charged) *
      star (blockUnitary g.1 (blockUnitary (linkedDual g.1) g.2) : Operator I) =
    hermitianCompletion (chargedRow (majoranaAct g Y).charged)
  rw [actual_completion_covariance, actual_charged_row_covariance]
  rfl

theorem actual_neutral_operator_covariance (g : MajoranaGroup I) (Y : MajoranaPair I) :
    (linkedOperatorUnitary g : Operator I) * neutralOperator Y.neutral *
      star (linkedOperatorUnitary g : Operator I) = neutralOperator (majoranaAct g Y).neutral := by
  change (blockUnitary g.1 (blockUnitary (linkedDual g.1) g.2) : Operator I) *
      hermitianCompletion (neutralRow Y.neutral) *
      star (blockUnitary g.1 (blockUnitary (linkedDual g.1) g.2) : Operator I) =
    hermitianCompletion (neutralRow (majoranaAct g Y).neutral)
  rw [actual_completion_covariance, actual_neutral_row_covariance]
  rfl

theorem actual_linked_left_grade (g : MajoranaGroup I) :
    (linkedOperatorUnitary g : Operator I) * leftProjection =
      leftProjection * (linkedOperatorUnitary g : Operator I) := by
  simp [linkedOperatorUnitary, blockUnitary, leftProjection, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul]

theorem actual_linked_dual_grade (g : MajoranaGroup I) :
    (linkedOperatorUnitary g : Operator I) * dualProjection =
      dualProjection * (linkedOperatorUnitary g : Operator I) := by
  simp [linkedOperatorUnitary, blockUnitary, dualProjection, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul]

theorem actual_linked_antidual_swap (g : MajoranaGroup I) :
    (linkedOperatorUnitary g : Operator I) * dualSwap =
      dualSwap * TraceSeparation.entryConj (linkedOperatorUnitary g : Operator I) := by
  ext i j
  rcases i with (i | (i | i)) <;> rcases j with (j | (j | j)) <;>
    simp [linkedOperatorUnitary, blockUnitary, linkedDual, dualSwap,
      TraceSeparation.entryConj, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromRows, Matrix.fromCols, Matrix.one_apply]

theorem actual_complex_swap_gives_real_antidual
    (D : Matrix (Carrier I) (Carrier I) ℂ) (T : Matrix (Carrier I) (Carrier I) ℂ)
    (swap : D * T = T * TraceSeparation.entryConj D) :
    realify D * realAntiDual T = realAntiDual T * realify D := by
  have conjugation := actual_real_conjugation_square D
  calc
    _ = realify (D*T) * coordinateConjugation := by rw [realAntiDual, realify_mul, mul_assoc]
    _ = realify (T * TraceSeparation.entryConj D) * coordinateConjugation := by rw [swap]
    _ = realify T * (realify (TraceSeparation.entryConj D) * coordinateConjugation) := by
      rw [realify_mul, mul_assoc]
    _ = realify T * (coordinateConjugation * realify D) := by rw [conjugation]
    _ = _ := by rw [realAntiDual, mul_assoc]

theorem actual_unitary_conjugation_intertwines
    {K : Type*} [Fintype K] [DecidableEq K]
    (D : unitary (Matrix K K ℂ)) (A B : Matrix K K ℂ)
    (h : (D : Matrix K K ℂ) * A * star (D : Matrix K K ℂ) = B) :
    (D : Matrix K K ℂ) * A = B * (D : Matrix K K ℂ) := by
  rw [← h, mul_assoc, D.prop.1, mul_one]

theorem original_majorana_arrow_constructs_whole_real_packet_arrow
    (g : MajoranaGroup I) (Y : MajoranaPair I) :
    ∃ O : unitary (RealOperator I), ∀ leg,
      (O : RealOperator I) * actualRealOperators Y leg =
        actualRealOperators (majoranaAct g Y) leg * (O : RealOperator I) := by
  let D : unitary (Operator I) := linkedOperatorUnitary g
  refine ⟨realifyUnitary D,?_⟩
  intro leg
  cases leg with
  | complexLinearity => exact realify_commutes_complexStructure (D : Operator I)
  | leftGrade =>
    change realify (D : Operator I) * realify leftProjection = realify leftProjection * realify (D : Operator I)
    rw [← realify_mul, ← realify_mul, actual_linked_left_grade]
  | dualGrade =>
    change realify (D : Operator I) * realify dualProjection = realify dualProjection * realify (D : Operator I)
    rw [← realify_mul, ← realify_mul, actual_linked_dual_grade]
  | antiDual =>
    change realify (D : Operator I) * realAntiDual (dualSwap : Operator I) =
      realAntiDual (dualSwap : Operator I) * realify (D : Operator I)
    exact actual_complex_swap_gives_real_antidual (I := I) (D : Operator I)
      (dualSwap : Operator I) (actual_linked_antidual_swap g)
  | charged =>
    change realify (D : Operator I) * realify (chargedOperator Y.charged) =
      realify (chargedOperator (majoranaAct g Y).charged) * realify (D : Operator I)
    rw [← realify_mul, ← realify_mul,
      actual_unitary_conjugation_intertwines D _ _ (actual_charged_operator_covariance g Y)]
  | neutral =>
    change realify (D : Operator I) * realify (neutralOperator Y.neutral) =
      realify (neutralOperator (majoranaAct g Y).neutral) * realify (D : Operator I)
    rw [← realify_mul, ← realify_mul,
      actual_unitary_conjugation_intertwines D _ _ (actual_neutral_operator_covariance g Y)]

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
