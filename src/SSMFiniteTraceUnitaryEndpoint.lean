import SSMOriginalSpaceImplementer
import SSMUnitaryFlavorAction

/-! CSP-S Theorem 7.6: finite complex mixed traces yield an actual common
unitary on the original C^N, including reducible generated subalgebras. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteWords
open MatrixGram UnitaryImplementation

theorem finite_hermitian_trace_original_unitary (N : ℕ) (hN : 0<N)
    (g h : Bool → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*N*N-1)) :
    ∃ U : unitary (Mat (Fin N)), ∀ b, h b=U.val*g b*star U.val := by
  let E := finiteHermitianTraceReconstruction N hN g h hg hh ht
  obtain ⟨U, hU⟩ := trace_preserving_star_equiv_original_unitary
    (Generated g hg) (Generated h hh) E
    (finiteHermitianTraceReconstruction_preserves_trace N hN g h hg hh ht)
  refine ⟨U, ?_⟩
  intro b
  have he := hU (generatedWord g hg [b])
  have hgen : (E (generatedWord g hg [b])).val=h b :=
    finiteHermitianTraceReconstruction_generator N hN g h hg hh ht b
  rw [hgen] at he
  simpa only [generatedWord, word, mul_one] using he

theorem finite_hermitian_trace_iff_original_unitary (N : ℕ) (hN : 0<N)
    (g h : Bool → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian) :
    TraceWordsEqual g h (2*N*N-1) ↔
      ∃ U : unitary (Mat (Fin N)), ∀ b, h b=U.val*g b*star U.val := by
  constructor
  · exact finite_hermitian_trace_original_unitary N hN g h hg hh
  · rintro ⟨U, hU⟩ w _hw
    have heq : h=fun b => Flavor.conjugate U (g b) := funext hU
    rw [heq]
    exact (Flavor.trace_words_conjugate U g w).symm

theorem three_by_three_trace_words_seventeen_iff_original_unitary
    (g h : Bool → Mat (Fin 3))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian) :
    TraceWordsEqual g h 17 ↔
      ∃ U : unitary (Mat (Fin 3)), ∀ b, h b=U.val*g b*star U.val := by
  exact finite_hermitian_trace_iff_original_unitary 3 (by omega) g h hg hh

end AASCKleinGordon.StructuralSM.FiniteWords
