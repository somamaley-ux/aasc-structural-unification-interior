import SSMRealFiniteTraceEndpoint

/-! Additive companion to the frozen12 real/family chain. Orthogonal real
intertwining preserves the explicit Hermitian-encoded finite trace package.
No complex-structure/dual-preservation hypothesis is required for this algebraic
converse; those remain actual equations in the consuming Majorana tuple. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RealImplementation
open Matrix
variable {n ι : Type*} [Fintype n] [DecidableEq n]

def complexifyOrthogonal (O : Matrix n n ℝ) (left : Oᵀ * O = 1)
    (right : O * Oᵀ = 1) : unitary (Matrix n n ℂ) := by
  let f : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have starO : star (f O) = f Oᵀ := (complexify_transpose O).symm
  refine ⟨f O, ?_, ?_⟩
  · rw [starO, ← map_mul, left, map_one]
  · rw [starO, ← map_mul, right, map_one]

theorem orthogonal_preserves_encoded_finite_traces
    (N : ℕ) (hN : 0 < N) (A B : ι → Matrix (Fin N) (Fin N) ℝ)
    (O : Matrix (Fin N) (Fin N) ℝ) (left : Oᵀ * O = 1) (right : O * Oᵀ = 1)
    (intertwines : ∀ i, O * A i = B i * O) :
    FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding A) (realHermitianEncoding B) (2*N*N-1) := by
  let f : Matrix (Fin N) (Fin N) ℝ →+* Matrix (Fin N) (Fin N) ℂ :=
    Complex.ofRealHom.mapMatrix
  let U := complexifyOrthogonal O left right
  have original (i : ι) : U.val * (A i).map Complex.ofReal =
      (B i).map Complex.ofReal * U.val := by
    change f O * f (A i) = f (B i) * f O
    rw [← map_mul, ← map_mul, intertwines i]
  have adjoint (i : ι) : U.val * star ((A i).map Complex.ofReal) =
      star ((B i).map Complex.ofReal) * U.val := by
    rw [← complexify_transpose, ← complexify_transpose]
    exact unitary_intertwines_transpose (A i) (B i) U (original i)
  have encoded (b : Bool × ι) : U.val * realHermitianEncoding A b =
      realHermitianEncoding B b * U.val := by
    rcases b with ⟨b, i⟩
    cases b
    · simp only [realHermitianEncoding, mul_add, add_mul, original i, adjoint i]
    · simp only [realHermitianEncoding, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
        original i, adjoint i]
  apply (FiniteFamilies.finite_family_hermitian_trace_iff_original_unitary N hN
    (realHermitianEncoding A) (realHermitianEncoding B)
    (real_encoding_hermitian A) (real_encoding_hermitian B)).mpr
  refine ⟨U, ?_⟩
  intro b
  calc
    realHermitianEncoding B b = realHermitianEncoding B b * (U.val * star U.val) := by
      rw [U.property.2, mul_one]
    _ = (realHermitianEncoding B b * U.val) * star U.val := (mul_assoc _ _ _).symm
    _ = U.val * realHermitianEncoding A b * star U.val := by rw [← encoded b]

theorem finite_real_encoded_traces_iff_orthogonal
    (N : ℕ) (hN : 0 < N) (A B : ι → Matrix (Fin N) (Fin N) ℝ) :
    FiniteFamilies.TraceWordsEqual
      (realHermitianEncoding A) (realHermitianEncoding B) (2*N*N-1) ↔
      ∃ O : Matrix (Fin N) (Fin N) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        ∀ i, O * A i = B i * O := by
  constructor
  · exact finite_real_encoded_traces_construct_orthogonal N hN A B
  · rintro ⟨O, left, right, inter⟩
    exact orthogonal_preserves_encoded_finite_traces N hN A B O left right inter

end AASCKleinGordon.StructuralSM.RealImplementation
