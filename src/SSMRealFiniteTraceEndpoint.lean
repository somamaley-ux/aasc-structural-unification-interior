import SSMFiniteFamilyUnitaryEndpoint
import SSMRealOrthogonalImplementation

/-! A finite complex-trace package for arbitrary real matrix families, including
nonsymmetric generators. Both Hermitian parts are actual coefficient formulas.
Trace equality constructs a complex unitary, then constructs a real orthogonal
implementer; no implementation or decomposition is received as a certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RealImplementation
open Matrix
open AASCKleinGordon.StructuralSM.MatrixGram
variable {ι n : Type*} [Fintype n] [DecidableEq n]

def realHermitianEncoding (A : ι → Matrix n n ℝ) : Bool × ι → Matrix n n ℂ
  | (false, i) => (A i).map Complex.ofReal + star ((A i).map Complex.ofReal)
  | (true, i) => Complex.I • ((A i).map Complex.ofReal - star ((A i).map Complex.ofReal))

omit [Fintype n] [DecidableEq n] in
theorem real_encoding_hermitian (A : ι → Matrix n n ℝ) (b : Bool × ι) :
    (realHermitianEncoding A b).IsHermitian := by
  rcases b with ⟨b, i⟩
  cases b
  · change star ((A i).map Complex.ofReal + star ((A i).map Complex.ofReal)) =
      (A i).map Complex.ofReal + star ((A i).map Complex.ofReal)
    simp only [star_add, star_star, add_comm]
  · change star (Complex.I • ((A i).map Complex.ofReal - star ((A i).map Complex.ofReal))) =
      Complex.I • ((A i).map Complex.ofReal - star ((A i).map Complex.ofReal))
    simp only [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, smul_sub]
    abel

omit [DecidableEq n] in
theorem encoded_intertwining_recovers_original
    (A B : ι → Matrix n n ℝ) (U : Matrix n n ℂ)
    (eqs : ∀ b, U * realHermitianEncoding A b = realHermitianEncoding B b * U) :
    ∀ i, U * (A i).map Complex.ofReal = (B i).map Complex.ofReal * U := by
  intro i
  have hs := eqs (false, i)
  have hk := eqs (true, i)
  change U * ((A i).map Complex.ofReal + star ((A i).map Complex.ofReal)) =
    ((B i).map Complex.ofReal + star ((B i).map Complex.ofReal)) * U at hs
  change U * (Complex.I • ((A i).map Complex.ofReal - star ((A i).map Complex.ofReal))) =
    (Complex.I • ((B i).map Complex.ofReal - star ((B i).map Complex.ofReal))) * U at hk
  rw [mul_smul_comm, smul_mul_assoc] at hk
  have hk' := (smul_right_injective (M := Matrix n n ℂ) Complex.I_ne_zero) hk
  have combined := congrArg₂ (· + ·) hs hk'
  have two : (2 : ℂ) • (U * (A i).map Complex.ofReal) =
      (2 : ℂ) • ((B i).map Complex.ofReal * U) := by
    calc
      (2 : ℂ) • (U * (A i).map Complex.ofReal) =
          U * ((A i).map Complex.ofReal + star ((A i).map Complex.ofReal)) +
            U * ((A i).map Complex.ofReal - star ((A i).map Complex.ofReal)) := by
        simp only [two_smul]
        noncomm_ring
      _ = ((B i).map Complex.ofReal + star ((B i).map Complex.ofReal)) * U +
          ((B i).map Complex.ofReal - star ((B i).map Complex.ofReal)) * U := combined
      _ = (2 : ℂ) • ((B i).map Complex.ofReal * U) := by
        simp only [two_smul]
        noncomm_ring
  exact (smul_right_injective (M := Matrix n n ℂ) (by norm_num : (2 : ℂ) ≠ 0)) two

theorem finite_real_encoded_traces_construct_orthogonal
    (N : ℕ) (hN : 0 < N) (A B : ι → Matrix (Fin N) (Fin N) ℝ)
    (traces : FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding A) (realHermitianEncoding B) (2*N*N-1)) :
    ∃ O : Matrix (Fin N) (Fin N) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      ∀ i, O * A i = B i * O := by
  obtain ⟨U, hU⟩ := FiniteFamilies.finite_family_hermitian_trace_original_unitary N hN
    (realHermitianEncoding A) (realHermitianEncoding B)
    (real_encoding_hermitian A) (real_encoding_hermitian B) traces
  have inter : ∀ b, U.val * realHermitianEncoding A b = realHermitianEncoding B b * U.val := by
    intro b
    rw [hU b, mul_assoc, U.property.1, mul_one]
  exact complex_unitary_has_real_orthogonal_implementer A B U
    (encoded_intertwining_recovers_original A B U.val inter)

end AASCKleinGordon.StructuralSM.RealImplementation
