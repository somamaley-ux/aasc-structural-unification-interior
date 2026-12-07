import SSMSourceQualifiedRealification
import SSMComplexTraceConjugation

/-! The actual real-linear operator for a complex-antilinear swap. Its retained
intertwining equation derives the complex anti-dual equation after recovery of
complex linearity; no source-compatible implementing arrow is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Realification

open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

def coordinateConjugation : Matrix (I ⊕ I) (I ⊕ I) ℝ := fromBlocks 1 0 0 (-1)

theorem coordinateConjugation_square :
    (coordinateConjugation (I := I)) * coordinateConjugation = 1 := by
  simp [coordinateConjugation, fromBlocks_multiply]

theorem actual_real_conjugation_square (A : Matrix I I ℂ) :
    realify (TraceSeparation.entryConj A) * coordinateConjugation =
      coordinateConjugation * realify A := by
  ext i j
  cases i <;> cases j <;>
    simp [realify, coordinateConjugation, fromBlocks_multiply, realPart, imagPart,
      TraceSeparation.entryConj]

def realAntiDual (T : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  realify T * coordinateConjugation

theorem actual_real_antidual_intertwiner_reflects
    (T : Matrix I I ℂ) (O : unitary (Matrix (I ⊕ I) (I ⊕ I) ℝ))
    (hC : (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) * complexStructure =
      complexStructure * (O : Matrix (I ⊕ I) (I ⊕ I) ℝ))
    (hJ : (O : Matrix (I ⊕ I) (I ⊕ I) ℝ) * realAntiDual T =
      realAntiDual T * (O : Matrix (I ⊕ I) (I ⊕ I) ℝ)) :
    (unitaryFromOrthogonal O hC : Matrix I I ℂ) * T =
      T * TraceSeparation.entryConj (unitaryFromOrthogonal O hC : Matrix I I ℂ) := by
  let U := unitaryFromOrthogonal O hC
  have reconstructed : realify (U : Matrix I I ℂ) = O :=
    actual_orthogonal_complex_reconstruction O hC
  have swap := actual_real_conjugation_square (U : Matrix I I ℂ)
  have hj : realify (U : Matrix I I ℂ) * realify T * coordinateConjugation =
      realify T * realify (TraceSeparation.entryConj (U : Matrix I I ℂ)) * coordinateConjugation := by
    calc
      _ = realify (U : Matrix I I ℂ) * (realify T * coordinateConjugation) := by rw [mul_assoc]
      _ = (realify T * coordinateConjugation) * realify (U : Matrix I I ℂ) := by
        simpa only [realAntiDual, reconstructed] using hJ
      _ = realify T * (coordinateConjugation * realify (U : Matrix I I ℂ)) := by rw [mul_assoc]
      _ = realify T * (realify (TraceSeparation.entryConj (U : Matrix I I ℂ)) * coordinateConjugation) := by
        rw [← swap]
      _ = _ := by rw [mul_assoc]
  have h := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℝ => M * coordinateConjugation) hj
  simp only [mul_assoc, coordinateConjugation_square, mul_one] at h
  apply realify_injective
  simpa only [realify_mul] using h

end AASCKleinGordon.StructuralSM.SourceQualified.Realification
