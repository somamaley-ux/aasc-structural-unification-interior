import SSMFiniteFamilyTracePreservingConstruction
import SSMOriginalSpaceImplementer

/-! Arbitrary-family version of the finite Hermitian trace theorem. The word
bound depends on the original matrix dimension, not on a chosen generator pair.
The original-space unitary is derived from the constructed trace-star equivalence. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteFamilies
open MatrixGram UnitaryImplementation
variable {ι : Type*}

theorem finite_family_hermitian_trace_original_unitary (N : ℕ) (hN : 0 < N)
    (g h : ι → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*N*N-1)) :
    ∃ U : unitary (Mat (Fin N)), ∀ b, h b = U.val * g b * star U.val := by
  let E := finiteHermitianTraceReconstruction N hN g h hg hh ht
  obtain ⟨U, hU⟩ := trace_preserving_star_equiv_original_unitary
    (Generated g hg) (Generated h hh) E
    (finiteHermitianTraceReconstruction_preserves_trace N hN g h hg hh ht)
  refine ⟨U, ?_⟩
  intro b
  have he := hU (generatedWord g hg [b])
  have hgen : (E (generatedWord g hg [b])).val = h b :=
    finiteHermitianTraceReconstruction_generator N hN g h hg hh ht b
  rw [hgen] at he
  simpa only [generatedWord, word, mul_one] using he

theorem family_word_unitary_conjugate {n : Type*} [Fintype n] [DecidableEq n]
    (g h : ι → Mat n) (U : unitary (Mat n))
    (intertwines : ∀ b, h b = U.val * g b * star U.val) (w : List ι) :
    word h w = U.val * word g w * star U.val := by
  induction w with
  | nil => simpa only [word, mul_one] using U.property.2.symm
  | cons b w ih =>
    simp only [word, intertwines b, ih]
    calc
      (U.val * g b * star U.val) * (U.val * word g w * star U.val) =
          U.val * g b * (star U.val * U.val) * word g w * star U.val := by noncomm_ring
      _ = U.val * (g b * word g w) * star U.val := by rw [U.property.1]; noncomm_ring

theorem finite_family_hermitian_trace_iff_original_unitary (N : ℕ) (hN : 0 < N)
    (g h : ι → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian) :
    TraceWordsEqual g h (2*N*N-1) ↔
      ∃ U : unitary (Mat (Fin N)), ∀ b, h b = U.val * g b * star U.val := by
  constructor
  · exact finite_family_hermitian_trace_original_unitary N hN g h hg hh
  · rintro ⟨U, hU⟩ w _
    rw [family_word_unitary_conjugate g h U hU w, Matrix.trace_mul_cycle,
      U.property.1, one_mul]

end AASCKleinGordon.StructuralSM.FiniteFamilies
