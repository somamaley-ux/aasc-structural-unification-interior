import SSMSourceQualifiedMajoranaOperatorCoordinates

/-! The actual fixed swap, rather than an assumed source-compatibility flag,
forces the dual block of a three-grade arrow. This remains an operator-level
connecting lemma; the real finite trace receiver must supply the swap equation.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates

open Matrix
open AASCKleinGordon.StructuralSM SourceQualified.Stabilizer
variable {I : Type*} [Fintype I] [DecidableEq I]

def threeMatrix (UL UD UE : unitary (Matrix I I ℂ)) : Operator I :=
  fromBlocks (UL : Matrix I I ℂ) 0 0
    (fromBlocks (UD : Matrix I I ℂ) 0 0 (UE : Matrix I I ℂ))

theorem actual_swap_forces_linked_dual
    (UL UD UE : unitary (Matrix I I ℂ))
    (h : threeMatrix UL UD UE * dualSwap =
      dualSwap * TraceSeparation.entryConj (threeMatrix UL UD UE)) :
    UD = linkedDual UL := by
  apply Subtype.ext
  ext i j
  have entry := congrArg (fun M : Operator I => M (Sum.inr (Sum.inl i)) (Sum.inl j)) h
  simpa [threeMatrix, dualSwap, TraceSeparation.entryConj, linkedDual,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows, Matrix.fromCols,
    Matrix.one_apply] using entry

theorem actual_charged_operator_reflects_arrow
    (UL UD UE : unitary (Matrix I I ℂ)) (Y Z : Matrix I I ℂ)
    (h : threeMatrix UL UD UE * chargedOperator Y = chargedOperator Z * threeMatrix UL UD UE) :
    (UL : Matrix I I ℂ) * Y * star (UE : Matrix I I ℂ) = Z := by
  have upper : (UL : Matrix I I ℂ) * Y = Z * (UE : Matrix I I ℂ) := by
    ext i j
    have entry := congrArg (fun M : Operator I => M (Sum.inl i) (Sum.inr (Sum.inr j))) h
    simpa [threeMatrix, chargedOperator, chargedRow, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromCols] using entry
  rw [upper, mul_assoc, UE.prop.2, mul_one]

theorem actual_neutral_operator_reflects_arrow
    (UL UD UE : unitary (Matrix I I ℂ)) (K L : Matrix I I ℂ)
    (h : threeMatrix UL UD UE * neutralOperator K = neutralOperator L * threeMatrix UL UD UE) :
    (UD : Matrix I I ℂ) * K * star (UL : Matrix I I ℂ) = L := by
  have lower : (UD : Matrix I I ℂ) * K = L * (UL : Matrix I I ℂ) := by
    ext i j
    have entry := congrArg (fun M : Operator I => M (Sum.inr (Sum.inl i)) (Sum.inl j)) h
    simpa [threeMatrix, neutralOperator, neutralRow, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromCols, Matrix.conjTranspose_apply,
      Matrix.star_apply] using entry
  rw [lower, mul_assoc, UL.prop.2, mul_one]

theorem actual_linked_three_arrow_reflects_majorana_pair
    (UL UD UE : unitary (Matrix I I ℂ)) (Y Z : MajoranaPair I)
    (swap : threeMatrix UL UD UE * dualSwap =
      dualSwap * TraceSeparation.entryConj (threeMatrix UL UD UE))
    (charged : threeMatrix UL UD UE * chargedOperator Y.charged =
      chargedOperator Z.charged * threeMatrix UL UD UE)
    (neutral : threeMatrix UL UD UE * neutralOperator Y.neutral =
      neutralOperator Z.neutral * threeMatrix UL UD UE) :
    majoranaAct (UL,UE) Y = Z := by
  have dual := actual_swap_forces_linked_dual UL UD UE swap
  apply MajoranaPair.ext
  · exact actual_charged_operator_reflects_arrow UL UD UE _ _ charged
  · change (linkedDual UL : Matrix I I ℂ) * Y.neutral * star (UL : Matrix I I ℂ) = _
    rw [← dual]
    exact actual_neutral_operator_reflects_arrow UL UD UE _ _ neutral

end AASCKleinGordon.StructuralSM.SourceQualified.MajoranaCoordinates
