import SSMProjectionUnitaryEquivalence

/-! Convert the constructed original-space isometry to a unitary matrix and
obtain actual partial isometries between equal-rank projection ranges. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def matrixUnitaryFromIsometry
    (U : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n) : unitary (Mat n) :=
  ⟨euclideanStarAlgEquiv.symm (isometryEndUnitary U).val, by
    constructor
    · have h := congrArg euclideanStarAlgEquiv.symm (isometryEndUnitary U).property.1
      simpa only [map_mul, map_star, map_one] using h
    · have h := congrArg euclideanStarAlgEquiv.symm (isometryEndUnitary U).property.2
      simpa only [map_mul, map_star, map_one] using h⟩

theorem matrixUnitaryFromIsometry_conjugation
    (U : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n) (p : Mat n) :
    euclideanStarAlgEquiv
      ((matrixUnitaryFromIsometry U).val*p*star (matrixUnitaryFromIsometry U).val) =
      (Unitary.conjStarAlgAut ℂ (Module.End ℂ (EuclideanSpace ℂ n))
        (isometryEndUnitary U)) (euclideanStarAlgEquiv p) := by
  change euclideanStarAlgEquiv
      (euclideanStarAlgEquiv.symm (isometryEndUnitary U).val*p*
        star (euclideanStarAlgEquiv.symm (isometryEndUnitary U).val)) = _
  rw [map_mul, map_mul, map_star, StarAlgEquiv.apply_symm_apply]
  rfl

theorem equal_rank_matrix_projections_unitary
    (p q : Mat n) (hp : IsProjection p) (hq : IsProjection q)
    (hrank : projectionRank p = projectionRank q) :
    ∃ U : unitary (Mat n), U.val*p*star U.val=q := by
  obtain ⟨U, hU⟩ := equal_rank_matrix_projections_original_space_unitary p q hp hq hrank
  refine ⟨matrixUnitaryFromIsometry U, ?_⟩
  apply euclideanStarAlgEquiv.injective
  change euclideanStarAlgEquiv
    ((matrixUnitaryFromIsometry U).val*p*star (matrixUnitaryFromIsometry U).val)=
      euclideanStarAlgEquiv q
  rw [matrixUnitaryFromIsometry_conjugation]
  exact hU

theorem equal_rank_matrix_projections_partial_isometry
    (p q : Mat n) (hp : IsProjection p) (hq : IsProjection q)
    (hrank : projectionRank p = projectionRank q) :
    ∃ w : Mat n, star w*w=p ∧ w*star w=q ∧ w*p=w ∧ q*w=w := by
  obtain ⟨U, hU⟩ := equal_rank_matrix_projections_unitary p q hp hq hrank
  let w := U.val*p
  have hwp : w*p=w := by dsimp only [w]; rw [mul_assoc, hp.2]
  have hww : star w*w=p := by
    calc
      star w*w = p*(star U.val*U.val)*p := by
        dsimp only [w]
        rw [star_mul, hp.1]
        noncomm_ring
      _ = p := by rw [Unitary.coe_star_mul_self, mul_one, hp.2]
  have hww' : w*star w=q := by
    calc
      w*star w = U.val*(p*p)*star U.val := by
        dsimp only [w]
        rw [star_mul, hp.1]
        noncomm_ring
      _ = q := by rw [hp.2, hU]
  refine ⟨w, hww, hww', hwp, ?_⟩
  calc
    q*w = (w*star w)*w := by rw [hww']
    _ = w*(star w*w) := mul_assoc _ _ _
    _ = w := by rw [hww, hwp]

end AASCKleinGordon.StructuralSM.UnitaryImplementation
