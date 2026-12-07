import SSMSourceQualifiedQuarkStabilizer

/-! Source-Gram and scalar-remnant calculations for a linked neutral tensor.
The arrow equations are actual matrix equations. A physical Majorana receiver
must identify targetU with the dual of sourceU; independent target/source bases
are not silently identified here. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open Matrix
open AASCKleinGordon.StructuralSM Flavor MatrixGram
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem fixed_arrow_preserves_source_gram (targetU sourceU : unitary (Mat I))
    (M : Mat I) (fixed : (targetU : Mat I) * M * star (sourceU : Mat I) = M) :
    conjugate sourceU (star M * M) = star M * M := by
  have h := congrArg (fun X : Mat I => star X * X) fixed
  simpa only [conjugate, Matrix.star_mul, star_star, mul_assoc,
    ← mul_assoc (star (targetU : Mat I)) (targetU : Mat I),
    targetU.prop.1, one_mul] using h

theorem simple_charged_linked_neutral_forces_common_scalar [Nonempty I]
    (charged neutral : Mat I) (d : I → ℂ) (simple : Function.Injective d)
    (anchor : charged * star charged = diagonal d)
    (linked : ∀ i j, i ≠ j → (star neutral * neutral) i j ≠ 0)
    (fullRank : IsUnit charged)
    (left right dual : unitary (Mat I))
    (chargedFixed : (left : Mat I) * charged * star (right : Mat I) = charged)
    (neutralFixed : (dual : Mat I) * neutral * star (left : Mat I) = neutral) :
    ∃ phase : unitary ℂ, left = scalarPhase phase ∧ right = scalarPhase phase := by
  have chargedGram : conjugate left (charged * star charged) = charged * star charged := by
    have h := congrArg (fun X : Mat I => X * star X) chargedFixed
    simpa only [conjugate, Matrix.star_mul, star_star, mul_assoc,
      ← mul_assoc (star (right : Mat I)) (right : Mat I),
      right.prop.1, one_mul] using h
  have first := (unitary_conjugate_fixed_iff_commutes left _).mp chargedGram
  rw [anchor] at first
  have second := (unitary_conjugate_fixed_iff_commutes left _).mp
    (fixed_arrow_preserves_source_gram dual left neutral neutralFixed)
  obtain ⟨z, hz⟩ := simple_anchor_linked_centralizer d simple (star neutral * neutral)
    (left : Mat I) linked first second
  obtain ⟨phase, _hphase, hleft⟩ := scalar_value_of_unitary_is_phase left z hz
  have same := full_rank_fixed_right_is_same_scalar left right charged fullRank z hz chargedFixed
  exact ⟨phase, hleft, same.symm.trans hleft⟩

theorem nonzero_congruence_tensor_forces_phase_square_one
    (neutral : Mat I) (nonzero : neutral ≠ 0) (z : unitary ℂ)
    (fixed : diagonal (fun _ => star (z : ℂ)) * neutral *
      diagonal (fun _ => star (z : ℂ)) = neutral) : (z : ℂ) ^ 2 = 1 := by
  have entry : ∃ i j, neutral i j ≠ 0 := by
    by_contra! h
    apply nonzero
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := entry
  have h := congrArg (fun M : Mat I => M i j) fixed
  simp only [diagonal_mul, mul_diagonal] at h
  have hz : (star (z : ℂ) * star (z : ℂ) - 1) * neutral i j = 0 := by
    linear_combination h
  have hs : star (z : ℂ) * star (z : ℂ) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hij)
  have hh := congrArg star hs
  simpa only [StarMul.star_mul, star_star, star_one, pow_two] using hh

theorem phase_square_one_iff_sign (z : unitary ℂ) :
    (z : ℂ) ^ 2 = 1 ↔ (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  exact sq_eq_one_iff

end AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
