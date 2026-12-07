import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.Order

/-! Uniform charged response from Primitive generation, PDF pp.14–16.
The occurrence carrier is arbitrary finite; no generation count or positive-response
certificate is assumed. These are matrix constituents, not a full physical P0 receipt. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

structure EdgePhases (I : Type*) where
  value : I → I → ℂ
  unit_norm : ∀ i j, ‖value i j‖ = 1
  reversal : ∀ i j, value j i = star (value i j)

def phaseResponse (z : EdgePhases I) (d : I → ℝ) : Matrix I I ℂ :=
  fun i j => if i = j then (d i : ℂ) else z.value i j

@[simp] theorem phaseResponse_diag (z : EdgePhases I) (d : I → ℝ) (i : I) :
    phaseResponse z d i i = (d i : ℂ) := by simp [phaseResponse]

@[simp] theorem phaseResponse_off (z : EdgePhases I) (d : I → ℝ)
    {i j : I} (h : i ≠ j) : phaseResponse z d i j = z.value i j := by
  simp [phaseResponse, h]

theorem phaseResponse_isHermitian (z : EdgePhases I) (d : I → ℝ) :
    (phaseResponse z d).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j; simp [conjTranspose_apply]
  · simp only [conjTranspose_apply, phaseResponse, if_neg h, if_neg (Ne.symm h)]
    rw [z.reversal, star_star]

theorem phaseResponse_rowRadius (z : EdgePhases I) (d : I → ℝ) (i : I) :
    (∑ j ∈ Finset.univ.erase i, ‖phaseResponse z d i j‖) =
      ((Fintype.card I - 1 : ℕ) : ℝ) := by
  calc
    _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [phaseResponse_off z d (Finset.ne_of_mem_erase hj).symm, z.unit_norm]
    _ = _ := by simp

/- The max-coordinate estimate adapts Mathlib.LinearAlgebra.Matrix.Gershgorin,
copyright 2023 Xavier Roblot, Apache 2.0 (mathlib LICENSE), retaining the actual
coordinate for the subsequent multiplicity proof. -/
/-- A maximum-coordinate eigenvector gives a particular Gershgorin row, not merely
an existential eigenvalue certificate. This will also control multiplicities. -/
theorem eigenvector_max_row {M : Matrix I I ℂ} {μ : ℂ} {v : I → ℂ}
    (hv : v ≠ 0) (he : M *ᵥ v = μ • v) :
    ∃ k, v k ≠ 0 ∧ (∀ j, ‖v j‖ ≤ ‖v k‖) ∧
      ‖M k k - μ‖ ≤ ∑ j ∈ Finset.univ.erase k, ‖M k j‖ := by
  haveI : Nonempty I := by
    by_contra h
    haveI : IsEmpty I := not_nonempty_iff.mp h
    exact hv (Subsingleton.elim _ _)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖v i‖)
  have hmax : ∀ j, ‖v j‖ ≤ ‖v k‖ := fun j =>
    hk ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
  have hne : v k ≠ 0 := by
    intro h
    apply hv
    ext j
    exact norm_le_zero_iff.mp (by simpa [h] using hmax j)
  refine ⟨k, hne, hmax, ?_⟩
  have hratio : ∀ j, ‖v j * (v k)⁻¹‖ ≤ 1 := by
    intro j
    rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr hne), one_mul]
    exact hmax j
  calc
    _ = ‖(M k k * v k - μ * v k) * (v k)⁻¹‖ := by congr 1; field_simp
    _ = ‖(M k k * v k - ∑ j, M k j * v j) * (v k)⁻¹‖ := by
      rw [show μ * v k = ∑ j, M k j * v j from (congrFun he k).symm]
    _ = ‖(∑ j ∈ Finset.univ.erase k, M k j * v j) * (v k)⁻¹‖ := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), ← neg_sub, neg_mul, norm_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase k, ‖M k j‖ * ‖v j * (v k)⁻¹‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp_rw [mul_assoc, norm_mul]))
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (norm_nonneg _) (hratio j)

theorem phaseResponse_eigenvalue_bound (z : EdgePhases I) (d : I → ℝ)
    {μ : ℝ} {v : I → ℂ} (hv : v ≠ 0)
    (he : phaseResponse z d *ᵥ v = (μ : ℂ) • v) :
    ∃ k, v k ≠ 0 ∧ |d k - μ| ≤ ((Fintype.card I - 1 : ℕ) : ℝ) := by
  obtain ⟨k, hk, _, hb⟩ := eigenvector_max_row hv he
  refine ⟨k, hk, ?_⟩
  simpa only [phaseResponse_diag, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, phaseResponse_rowRadius] using hb

theorem phaseResponse_posDef (z : EdgePhases I) (d : I → ℝ)
    (hd : ∀ i, ((Fintype.card I - 1 : ℕ) : ℝ) < d i) :
    (phaseResponse z d).PosDef := by
  let hH := phaseResponse_isHermitian z d
  apply hH.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hv : (⇑(hH.eigenvectorBasis i) : I → ℂ) ≠ 0 := by
    simpa using (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have he : phaseResponse z d *ᵥ ⇑(hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • ⇑(hH.eigenvectorBasis i) := by
    simpa only [Complex.real_smul] using hH.mulVec_eigenvectorBasis i
  obtain ⟨k, _, hb⟩ := phaseResponse_eigenvalue_bound z d hv he
  have := (abs_le.mp hb).2
  linarith [hd k]

end AASCKleinGordon.StructuralSM.GenerationPacket
