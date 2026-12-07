import SSMRealPolarIntertwiner

/-! A complex unitary equivalence of real operator families has an actual real
orthogonal implementer. Both real invertibility and polar normalization are
constructed. No chosen real/antiunitary-preserving implementer is assumed. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RealImplementation
open Matrix
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem complexify_transpose (A : Matrix n n ℝ) :
    (Aᵀ).map Complex.ofReal = star (A.map Complex.ofReal) := by
  ext i j
  simp [Matrix.map_apply, Matrix.transpose_apply, Matrix.star_apply]

theorem unitary_intertwines_transpose (A B : Matrix n n ℝ)
    (U : unitary (Matrix n n ℂ))
    (intertwines : U.val * A.map Complex.ofReal = B.map Complex.ofReal * U.val) :
    U.val * (Aᵀ).map Complex.ofReal = (Bᵀ).map Complex.ofReal * U.val := by
  have adjoint : star (A.map Complex.ofReal) * star U.val =
      star U.val * star (B.map Complex.ofReal) := by
    simpa only [Matrix.star_mul] using congrArg star intertwines
  rw [complexify_transpose, complexify_transpose]
  calc
    U.val * star (A.map Complex.ofReal) =
        U.val * (star (A.map Complex.ofReal) * star U.val) * U.val := by
      rw [mul_assoc, mul_assoc, U.property.1, mul_one]
    _ = U.val * (star U.val * star (B.map Complex.ofReal)) * U.val := by rw [adjoint]
    _ = (U.val * star U.val) * star (B.map Complex.ofReal) * U.val := by noncomm_ring
    _ = star (B.map Complex.ofReal) * U.val := by rw [U.property.2, one_mul]

theorem complex_unitary_has_real_orthogonal_implementer
    {ι : Type v} (A B : ι → Matrix n n ℝ) (U : unitary (Matrix n n ℂ))
    (intertwines : ∀ i, U.val * (A i).map Complex.ofReal =
      (B i).map Complex.ofReal * U.val) :
    ∃ O : Matrix n n ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ i, O * A i = B i * O := by
  let AA : ι ⊕ ι → Matrix n n ℝ := Sum.elim A (fun i => (A i)ᵀ)
  let BB : ι ⊕ ι → Matrix n n ℝ := Sum.elim B (fun i => (B i)ᵀ)
  have hAll : ∀ i, U.val * (AA i).map Complex.ofReal =
      (BB i).map Complex.ofReal * U.val := by
    intro i
    cases i with
    | inl i => exact intertwines i
    | inr i => exact unitary_intertwines_transpose (A i) (B i) U (intertwines i)
  have detUnit : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det U.val).mp (Unitary.isUnit_coe (U := U))
  obtain ⟨M, hdet, hM⟩ := complex_intertwiner_has_real_nonsingular_intertwiner
    AA BB U.val (isUnit_iff_ne_zero.mp detUnit) hAll
  exact real_polar_intertwiner A B M hdet (fun i => hM (.inl i)) (fun i => hM (.inr i))

end AASCKleinGordon.StructuralSM.RealImplementation
