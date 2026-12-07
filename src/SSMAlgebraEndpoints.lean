import SSMTracePreservingConstruction
import SSMSingularGramRightUnitary
import SSMNoEquivariantTriangleSelector

/-! Exact algebraic endpoints only. These do not assert a positive common SM
source, a Kernel license, unitary implementation of every finite algebra
isomorphism, or source-orbit equivalence. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.FiniteWords
open MatrixGram

theorem finite_hermitian_trace_star_algebra_construction (N : ℕ) (hN : 0<N)
    (g h : Bool → Mat (Fin N))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h (2*N*N-1)) :
    ∃ E : Generated g hg≃⋆ₐ[ℂ]Generated h hh,
      (∀ x,Matrix.trace (E x).val=Matrix.trace x.val) ∧
      ∀ b,(E (generatedWord g hg [b])).val=h b := by
  exact ⟨finiteHermitianTraceReconstruction N hN g h hg hh ht,
    finiteHermitianTraceReconstruction_preserves_trace N hN g h hg hh ht,
    finiteHermitianTraceReconstruction_generator N hN g h hg hh ht⟩

theorem three_by_three_trace_words_seventeen (g h : Bool → Mat (Fin 3))
    (hg : ∀ b, (g b).IsHermitian) (hh : ∀ b, (h b).IsHermitian)
    (ht : TraceWordsEqual g h 17) :
    ∃ E : Generated g hg≃⋆ₐ[ℂ]Generated h hh,
      (∀ x,Matrix.trace (E x).val=Matrix.trace x.val) ∧
      ∀ b,(E (generatedWord g hg [b])).val=h b := by
  exact finite_hermitian_trace_star_algebra_construction 3 (by omega) g h hg hh ht

end AASCKleinGordon.StructuralSM.FiniteWords

namespace AASCKleinGordon.StructuralSM.IsometryExtension
universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V]

theorem common_left_gram_unitary_lifts_singular_yukawa_pair
    (Yu Yd Zu Zd : V→ₗ[ℂ]V) (U : V≃ₗᵢ[ℂ]V)
    (hu : (U.toLinearMap.comp Yu).comp (U.toLinearMap.comp Yu).adjoint=Zu.comp Zu.adjoint)
    (hd : (U.toLinearMap.comp Yd).comp (U.toLinearMap.comp Yd).adjoint=Zd.comp Zd.adjoint) :
    ∃ Vu Vd : V≃ₗᵢ[ℂ]V,
      (U.toLinearMap.comp Yu).comp Vu.toLinearMap=Zu ∧
      (U.toLinearMap.comp Yd).comp Vd.toLinearMap=Zd := by
  exact ⟨singularRightUnitary _ _ hu,singularRightUnitary _ _ hd,
    singularRightUnitary_factor _ _ hu,singularRightUnitary_factor _ _ hd⟩

end AASCKleinGordon.StructuralSM.IsometryExtension
