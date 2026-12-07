import SSMProjectionMultiplicity
import SSMIsometryExtension
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Equal actual projection ranks construct an isometry of their ranges by
orthonormal coordinates. Its extension acts on the original representation
space; no Hilbert-space completion or given unitary is used. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
universe u v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V]

def equalRankSubspaceIsometry (S T : Submodule ℂ V)
    (h : Module.finrank ℂ S = Module.finrank ℂ T) : S ≃ₗᵢ[ℂ] T :=
  (stdOrthonormalBasis ℂ S).repr.trans
    ((stdOrthonormalBasis ℂ T).reindex (finCongr h.symm)).repr.symm

def equalRankSubspaceUnitary (S T : Submodule ℂ V)
    (h : Module.finrank ℂ S = Module.finrank ℂ T) : V ≃ₗᵢ[ℂ] V :=
  let L := T.subtypeₗᵢ.comp (equalRankSubspaceIsometry S T h).toLinearIsometry
  LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.injective_iff_surjective.mp L.extend.injective)

theorem equalRankSubspaceUnitary_apply (S T : Submodule ℂ V)
    (h : Module.finrank ℂ S = Module.finrank ℂ T) (x : S) :
    equalRankSubspaceUnitary S T h x = (equalRankSubspaceIsometry S T h x : V) := by
  exact LinearIsometry.extend_apply
    (T.subtypeₗᵢ.comp (equalRankSubspaceIsometry S T h).toLinearIsometry) x

theorem equalRankSubspaceUnitary_maps_range (S T : Submodule ℂ V)
    (h : Module.finrank ℂ S = Module.finrank ℂ T) :
    (∀ x : S, equalRankSubspaceUnitary S T h x ∈ T) ∧
      ∀ y : T, ∃ x : S, equalRankSubspaceUnitary S T h x = y := by
  constructor
  · intro x
    rw [equalRankSubspaceUnitary_apply]
    exact (equalRankSubspaceIsometry S T h x).property
  · intro y
    refine ⟨(equalRankSubspaceIsometry S T h).symm y, ?_⟩
    rw [equalRankSubspaceUnitary_apply, LinearIsometryEquiv.apply_symm_apply]

variable {n : Type u} [Fintype n] [DecidableEq n]

def euclideanProjectionRange (p : Mat n) : Submodule ℂ (EuclideanSpace ℂ n) :=
  LinearMap.range (Matrix.toEuclideanLin p)

theorem euclideanProjectionRange_finrank (p : Mat n) :
    Module.finrank ℂ (euclideanProjectionRange p) = projectionRank p := by
  calc
    Module.finrank ℂ (euclideanProjectionRange p) = p.rank := by
      symm
      simpa only [euclideanProjectionRange, Matrix.toLpLin_eq_toLin] using
        p.rank_eq_finrank_range_toLin (PiLp.basisFun 2 ℂ n) (PiLp.basisFun 2 ℂ n)
    _ = projectionRank p := by
      simp only [projectionRank, Matrix.rank, Matrix.toLin'_apply']

def projectionRangeIsometry (p q : Mat n) (h : projectionRank p = projectionRank q) :
    euclideanProjectionRange p ≃ₗᵢ[ℂ] euclideanProjectionRange q :=
  equalRankSubspaceIsometry (euclideanProjectionRange p) (euclideanProjectionRange q)
    (by simpa only [euclideanProjectionRange_finrank] using h)

def projectionRangeUnitary (p q : Mat n) (h : projectionRank p = projectionRank q) :
    EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
  equalRankSubspaceUnitary (euclideanProjectionRange p) (euclideanProjectionRange q)
    (by simpa only [euclideanProjectionRange_finrank] using h)

end AASCKleinGordon.StructuralSM.UnitaryImplementation
