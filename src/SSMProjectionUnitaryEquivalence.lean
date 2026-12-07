import SSMEqualRankRangeIsometry
import SSMProjectionCorners

/-! Construct a full original-space unitary conjugating equal-rank orthogonal
projections, using the range isometry and orthogonal extension already proved. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V]

theorem equalRankSubspaceUnitary_map (S T : Submodule ℂ V)
    (h : Module.finrank ℂ S = Module.finrank ℂ T) :
    S.map (equalRankSubspaceUnitary S T h).toLinearMap = T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (equalRankSubspaceUnitary_maps_range S T h).1 ⟨x, hx⟩
  · intro hy
    obtain ⟨x, hx⟩ := (equalRankSubspaceUnitary_maps_range S T h).2 ⟨y, hy⟩
    exact ⟨x.val, x.property, hx⟩

def isometryEndUnitary (U : V ≃ₗᵢ[ℂ] V) : unitary (Module.End ℂ V) :=
  ⟨U.toLinearMap, by
    constructor
    · change U.toLinearMap.adjoint * U.toLinearMap = 1
      rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
      ext x
      exact U.symm_apply_apply x
    · change U.toLinearMap * U.toLinearMap.adjoint = 1
      rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
      ext x
      exact U.apply_symm_apply x⟩

theorem conjugated_projection_range (P : Module.End ℂ V) (U : V ≃ₗᵢ[ℂ] V) :
    LinearMap.range ((Unitary.conjStarAlgAut ℂ (Module.End ℂ V)
      (isometryEndUnitary U)) P) = (LinearMap.range P).map U.toLinearMap := by
  change LinearMap.range (U.toLinearMap * P * U.toLinearMap.adjoint) = _
  rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  change LinearMap.range ((U.toLinearMap.comp P).comp U.symm.toLinearMap) = _
  rw [LinearMap.range_comp_of_range_eq_top _ U.symm.toLinearEquiv.range,
    LinearMap.range_comp]

theorem equal_rank_star_projections_unitarily_conjugate
    (P Q : Module.End ℂ V) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hrank : Module.finrank ℂ (LinearMap.range P) =
      Module.finrank ℂ (LinearMap.range Q)) :
    ∃ U : V ≃ₗᵢ[ℂ] V,
      (Unitary.conjStarAlgAut ℂ (Module.End ℂ V) (isometryEndUnitary U)) P = Q := by
  let U := equalRankSubspaceUnitary (LinearMap.range P) (LinearMap.range Q) hrank
  refine ⟨U, ?_⟩
  let F := Unitary.conjStarAlgAut ℂ (Module.End ℂ V) (isometryEndUnitary U)
  have hFP : IsStarProjection (F P) := by
    constructor
    · change F P * F P = F P
      rw [← map_mul, hP.isIdempotentElem]
    · change star (F P) = F P
      rw [← map_star, hP.isSelfAdjoint]
  apply (LinearMap.IsStarProjection.ext_iff hFP hQ).mpr
  rw [conjugated_projection_range]
  exact equalRankSubspaceUnitary_map _ _ hrank

variable {n : Type u} [Fintype n] [DecidableEq n]

def euclideanStarAlgEquiv : Mat n ≃⋆ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ n) :=
  { Matrix.toLpLinAlgEquiv (n := n) (R := ℂ) 2 with
    map_smul' := fun c X => (Matrix.toLpLin 2 2).map_smul c X
    map_star' := fun X => Matrix.toEuclideanLin_conjTranspose_eq_adjoint X }

theorem matrix_projection_to_euclidean (p : Mat n) (hp : IsProjection p) :
    IsStarProjection (euclideanStarAlgEquiv p) := by
  constructor
  · change euclideanStarAlgEquiv p * euclideanStarAlgEquiv p = euclideanStarAlgEquiv p
    rw [← map_mul, hp.2]
  · change star (euclideanStarAlgEquiv p) = euclideanStarAlgEquiv p
    rw [← map_star, hp.1]

theorem equal_rank_matrix_projections_original_space_unitary
    (p q : Mat n) (hp : IsProjection p) (hq : IsProjection q)
    (hrank : projectionRank p = projectionRank q) :
    ∃ U : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n,
      (Unitary.conjStarAlgAut ℂ (Module.End ℂ (EuclideanSpace ℂ n))
        (isometryEndUnitary U)) (euclideanStarAlgEquiv p) = euclideanStarAlgEquiv q := by
  apply equal_rank_star_projections_unitarily_conjugate _ _
    (matrix_projection_to_euclidean p hp) (matrix_projection_to_euclidean q hq)
  change Module.finrank ℂ (euclideanProjectionRange p) =
    Module.finrank ℂ (euclideanProjectionRange q)
  simpa only [euclideanProjectionRange_finrank] using hrank

end AASCKleinGordon.StructuralSM.UnitaryImplementation
