import SSMUnitaryFlavorAction

/-! Entrywise centralizer construction for an explicit simple anchor and linked
second tensor. The hypotheses are actual coefficient equations and nonzero
entries, not a received centralizer or generic-stabilizer conclusion. This is a
coefficient-stratum lemma; original source admission is not inferred. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem simple_diagonal_commutant_is_diagonal (d : I → ℂ)
    (simple : Function.Injective d) (U : Matrix I I ℂ)
    (commutes : U * diagonal d = diagonal d * U) :
    U = diagonal (fun i => U i i) := by
  have offdiag : ∀ i j, i ≠ j → U i j = 0 := by
    intro i j hij
    have h := congrArg (fun M : Matrix I I ℂ => M i j) commutes
    simp only [mul_diagonal, diagonal_mul] at h
    have hz : (d j - d i) * U i j = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with hd | hu
    · exact False.elim (hij (simple (sub_eq_zero.mp hd).symm))
    · exact hu
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h, offdiag i j h]

theorem diagonal_commutant_of_linked_tensor_is_scalar [Nonempty I]
    (B U : Matrix I I ℂ)
    (diagonalU : U = diagonal (fun i => U i i))
    (linked : ∀ i j, i ≠ j → B i j ≠ 0)
    (commutes : U * B = B * U) :
    ∃ z : ℂ, U = diagonal (fun _ => z) := by
  let base : I := Classical.choice inferInstance
  have same : ∀ i j, U i i = U j j := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · have h := congrArg (fun M : Matrix I I ℂ => M i j) commutes
      rw [diagonalU] at h
      simp only [diagonal_mul, mul_diagonal] at h
      have hz : (U i i - U j j) * B i j = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (linked i j hij))
  refine ⟨U base base, ?_⟩
  rw [diagonalU]
  congr 1
  funext i
  simpa only [diagonal_apply_eq] using same i base

theorem simple_anchor_linked_centralizer [Nonempty I]
    (d : I → ℂ) (simple : Function.Injective d) (B U : Matrix I I ℂ)
    (linked : ∀ i j, i ≠ j → B i j ≠ 0)
    (anchor : U * diagonal d = diagonal d * U)
    (second : U * B = B * U) :
    ∃ z : ℂ, U = diagonal (fun _ => z) :=
  diagonal_commutant_of_linked_tensor_is_scalar B U
    (simple_diagonal_commutant_is_diagonal d simple U anchor) linked second

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
