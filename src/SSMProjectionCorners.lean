import SSMMinimalProjectionTransport
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! Spectral projections and minimal-corner rigidity in the original matrix
representation. No block decomposition or unitary implementer is supplied. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.UnitaryImplementation
open MatrixGram
open scoped ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def realStarSubalgebra (A : StarSubalgebra ℂ (Mat n)) : StarSubalgebra ℝ (Mat n) :=
  { A.toSubalgebra.restrictScalars ℝ with
    star_mem' := fun h => A.star_mem' h }

theorem cfc_mem_matrix_subalgebra (A : StarSubalgebra ℂ (Mat n))
    (x : Mat n) (hx : x ∈ A) (f : ℝ → ℝ) : cfc f x ∈ A := by
  let R := realStarSubalgebra A
  have hc : IsClosed (R : Set (Mat n)) :=
    R.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  exact (StarAlgebra.elemental.le_of_mem hc hx) (cfc_apply_mem_elemental f x)

theorem projection_subordinate_eq_of_rank_le (p q : Mat n)
    (hp : IsProjection p) (hq : IsProjection q)
    (hpq : p * q = q) (hqp : q * p = q)
    (hr : projectionRank p ≤ projectionRank q) : q = p := by
  have hd : IsProjection (p - q) := by
    constructor
    · simp only [star_sub, hp.1, hq.1]
    · calc
        (p-q)*(p-q) = p*p-p*q-q*p+q*q := by noncomm_ring
        _ = p-q := by rw [hp.2, hq.2, hpq, hqp]; abel
  have ht : Matrix.trace p = Matrix.trace q + Matrix.trace (p-q) := by
    simp [Matrix.trace_sub]
  rw [trace_of_idempotent p hp.2, trace_of_idempotent q hq.2,
    trace_of_idempotent (p-q) hd.2] at ht
  have hn : projectionRank p = projectionRank q + projectionRank (p-q) := by
    exact_mod_cast ht
  have hz : projectionRank (p-q) = 0 := by omega
  have htzero : Matrix.trace (p-q) = 0 := by
    rw [trace_of_idempotent (p-q) hd.2, hz, Nat.cast_zero]
  have hpositive : (p-q).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (p-q)
    simpa only [← Matrix.star_eq_conjTranspose, hd.1, hd.2] using h
  have heq := hpositive.trace_eq_zero_iff.mp htzero
  exact (sub_eq_zero.mp heq).symm

def eigenProjection (x : Mat n) (hx : x.IsHermitian) (i : n) : Mat n :=
  hx.cfc (fun t => if t = hx.eigenvalues i then 1 else 0)

theorem eigenProjection_mem (A : StarSubalgebra ℂ (Mat n))
    (x : Mat n) (hx : x.IsHermitian) (hmem : x ∈ A) (i : n) :
    eigenProjection x hx i ∈ A := by
  rw [eigenProjection, ← hx.cfc_eq]
  exact cfc_mem_matrix_subalgebra A x hmem _

theorem eigenProjection_projection (x : Mat n) (hx : x.IsHermitian) (i : n) :
    IsProjection (eigenProjection x hx i) := by
  classical
  let D : Mat n := Matrix.diagonal
    (fun j => ((if hx.eigenvalues j = hx.eigenvalues i then 1 else 0 : ℝ) : ℂ))
  have hd : IsProjection D := by
    constructor
    · change D.IsHermitian
      apply Matrix.isHermitian_diagonal_iff.mpr
      intro j
      dsimp
      split_ifs <;> simp
    · dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      split_ifs <;> norm_num
  change IsProjection ((Unitary.conjStarAlgAut ℂ (Mat n) hx.eigenvectorUnitary) D)
  constructor
  · rw [← map_star, hd.1]
  · rw [← map_mul, hd.2]

theorem eigenProjection_ne_zero (x : Mat n) (hx : x.IsHermitian) (i : n) :
    eigenProjection x hx i ≠ 0 := by
  classical
  intro hz
  have hd := (Unitary.conjStarAlgAut ℂ (Mat n) hx.eigenvectorUnitary).injective
    (hz.trans (map_zero _).symm)
  have hii := congrFun (congrFun hd i) i
  simp at hii

theorem mul_eigenProjection (x : Mat n) (hx : x.IsHermitian) (i : n) :
    x * eigenProjection x hx i = (hx.eigenvalues i : ℂ) • eigenProjection x hx i := by
  classical
  conv_lhs => lhs; rw [hx.spectral_theorem]
  simp only [eigenProjection, Matrix.IsHermitian.cfc]
  rw [← map_mul, ← map_smul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext j
  dsimp [Function.comp_def]
  split_ifs with h
  · simp [h]
  · simp

end AASCKleinGordon.StructuralSM.UnitaryImplementation
