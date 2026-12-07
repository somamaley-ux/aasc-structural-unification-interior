import SSMProjectionCorners

/-! The first structural step in the proof of CSP-S Lemma 7.5:
a projection chosen by smallest nonzero representation rank has scalar corner.
The spectral projection used in the proof is constructed in the matrix algebra. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem minimal_corner_hermitian_scalar
    (A : StarSubalgebra ℂ (Mat n)) (p : A) (hp : IsProjection p.val)
    (hmin : ∀ q : A, q ≠ 0 → IsProjection q.val →
      p.val * q.val = q.val → q.val * p.val = q.val →
      projectionRank p.val ≤ projectionRank q.val)
    (x : A) (hx : x.val.IsHermitian)
    (hpx : p.val * x.val = x.val) (hxp : x.val * p.val = x.val) :
    ∃ r : ℝ, x.val = (r : ℂ) • p.val := by
  classical
  by_cases hz : x.val = 0
  · exact ⟨0, by simp [hz]⟩
  have hi : ∃ i : n, hx.eigenvalues i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hz (hx.eigenvalues_eq_zero_iff.mp (funext hn))
  obtain ⟨i, hi⟩ := hi
  let q := eigenProjection x.val hx i
  have hq : IsProjection q := eigenProjection_projection x.val hx i
  have hqzero : q ≠ 0 := eigenProjection_ne_zero x.val hx i
  have hmem : q ∈ A := eigenProjection_mem A x.val hx x.property i
  have hcoeff : (hx.eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast hi
  have heigen : x.val * q = (hx.eigenvalues i : ℂ) • q :=
    mul_eigenProjection x.val hx i
  have hpq : p.val * q = q := by
    apply smul_right_injective (M := Mat n) hcoeff
    calc
      (hx.eigenvalues i : ℂ) • (p.val * q) =
          p.val * ((hx.eigenvalues i : ℂ) • q) := (mul_smul_comm _ _ _).symm
      _ = p.val * (x.val * q) := by rw [heigen]
      _ = (p.val * x.val) * q := (mul_assoc _ _ _).symm
      _ = x.val * q := by rw [hpx]
      _ = (hx.eigenvalues i : ℂ) • q := heigen
  have hqp : q * p.val = q := by
    simpa only [star_mul, hp.1, hq.1] using congrArg star hpq
  have hqne : (⟨q, hmem⟩ : A) ≠ 0 := by
    intro h
    exact hqzero (congrArg Subtype.val h)
  have hqe : q = p.val := projection_subordinate_eq_of_rank_le p.val q hp hq hpq hqp
    (hmin ⟨q, hmem⟩ hqne hq hpq hqp)
  exact ⟨hx.eigenvalues i, by simpa only [hqe, hxp] using heigen⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
