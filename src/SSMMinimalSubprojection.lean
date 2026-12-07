import SSMProjectionCorners

/-! Smallest-rank nonzero subprojections are chosen inside an actual corner.
This supports complement recursion without assuming that all minimal
projections have the same rank in different simple summands. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem exists_minimal_nonzero_subprojection
    (A : StarSubalgebra ℂ (Mat n)) (e : A) (he : IsProjection e.val) (hne : e ≠ 0) :
    ∃ p : A, p ≠ 0 ∧ IsProjection p.val ∧
      e.val * p.val = p.val ∧ p.val * e.val = p.val ∧
      ∀ q : A, q ≠ 0 → IsProjection q.val →
        p.val * q.val = q.val → q.val * p.val = q.val →
        projectionRank p.val ≤ projectionRank q.val := by
  classical
  let admissible : ℕ → Prop := fun k =>
    ∃ p : A, p ≠ 0 ∧ IsProjection p.val ∧
      e.val*p.val=p.val ∧ p.val*e.val=p.val ∧ projectionRank p.val=k
  have occupied : ∃ k, admissible k :=
    ⟨projectionRank e.val, e, hne, he, he.2, he.2, rfl⟩
  obtain ⟨p, hp, hproj, hep, hpe, hrank⟩ := Nat.find_spec occupied
  refine ⟨p, hp, hproj, hep, hpe, ?_⟩
  intro q hq hqproj hpq hqp
  have heq : e.val*q.val=q.val := by
    calc
      e.val*q.val = e.val*(p.val*q.val) := by rw [hpq]
      _ = (e.val*p.val)*q.val := (mul_assoc _ _ _).symm
      _ = q.val := by rw [hep, hpq]
  have hqe : q.val*e.val=q.val := by
    calc
      q.val*e.val = (q.val*p.val)*e.val := by rw [hqp]
      _ = q.val*(p.val*e.val) := mul_assoc _ _ _
      _ = q.val := by rw [hpe, hqp]
  rw [hrank]
  exact Nat.find_min' occupied ⟨q, hq, hqproj, heq, hqe, rfl⟩

end AASCKleinGordon.StructuralSM.UnitaryImplementation
