import SSMFiniteTraceUnitaryEndpoint
import SSMSingularGramRightUnitary

/-! CSP-S Corollary 7.7 on actual coefficient matrices, including all singular
and zero maps: mixed left-Gram traces characterize the full flavor orbit. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.Flavor
open MatrixGram UnitaryImplementation FiniteWords
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem matrix_same_left_gram_right_unitary (Y Z : Mat n)
    (h : Y*star Y=Z*star Z) : ∃ V : unitary (Mat n), Y*V.val=Z := by
  let F : Mat n ≃⋆ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ n) := euclideanStarAlgEquiv
  have hop : (F Y).comp (F Y).adjoint=(F Z).comp (F Z).adjoint := by
    have he := congrArg F h
    simpa only [map_mul, map_star] using he
  obtain ⟨V, hV⟩ :=
    (IsometryExtension.same_left_gram_iff_right_unitary (F Y) (F Z)).mp hop
  refine ⟨matrixUnitaryFromIsometry V, ?_⟩
  apply F.injective
  change F (Y*(matrixUnitaryFromIsometry V).val)=F Z
  rw [map_mul]
  have hvimage : F (matrixUnitaryFromIsometry V).val=V.toLinearMap := by
    change euclideanStarAlgEquiv
      (euclideanStarAlgEquiv.symm (isometryEndUnitary V).val)=V.toLinearMap
    exact StarAlgEquiv.apply_symm_apply _ _
  rw [hvimage]
  exact hV

omit [DecidableEq n] in
theorem leftGrams_hermitian (Y : YukawaPair n) (b : Bool) :
    (leftGrams Y b).IsHermitian := by
  cases b <;> change star (_*star _)=_*star _ <;> simp only [star_mul, star_star]

theorem common_gram_unitary_lifts_flavor (Y Z : YukawaPair n)
    (U : unitary (Mat n))
    (hU : ∀ b, leftGrams Z b=conjugate U (leftGrams Y b)) :
    ∃ g : FlavorGroup n, g • Y=Z := by
  have hup : (U.val*Y.up)*star (U.val*Y.up)=Z.up*star Z.up := by
    calc
      (U.val*Y.up)*star (U.val*Y.up) = U.val*(Y.up*star Y.up)*star U.val := by
        rw [star_mul]; noncomm_ring
      _ = Z.up*star Z.up := (hU true).symm
  have hdown : (U.val*Y.down)*star (U.val*Y.down)=Z.down*star Z.down := by
    calc
      (U.val*Y.down)*star (U.val*Y.down) = U.val*(Y.down*star Y.down)*star U.val := by
        rw [star_mul]; noncomm_ring
      _ = Z.down*star Z.down := (hU false).symm
  obtain ⟨Vu, hVu⟩ := matrix_same_left_gram_right_unitary (U.val*Y.up) Z.up hup
  obtain ⟨Vd, hVd⟩ := matrix_same_left_gram_right_unitary (U.val*Y.down) Z.down hdown
  let g : FlavorGroup n := (U, star Vu, star Vd)
  refine ⟨g, ?_⟩
  calc
    g • Y = ⟨Z.up, Z.down⟩ := by
      change act g Y=⟨Z.up, Z.down⟩
      dsimp only [act, g]
      simp only [Unitary.coe_star, star_star]
      exact congrArg₂ YukawaPair.mk hVu hVd
    _ = Z := by cases Z; rfl

theorem finite_mixed_traces_iff_full_flavor_orbit (N : ℕ) (hN : 0<N)
    (Y Z : YukawaPair (Fin N)) :
    TraceWordsEqual (leftGrams Y) (leftGrams Z) (2*N*N-1) ↔
      ∃ g : FlavorGroup (Fin N), g • Y=Z := by
  constructor
  · intro ht
    obtain ⟨U, hU⟩ := finite_hermitian_trace_original_unitary N hN
      (leftGrams Y) (leftGrams Z) (leftGrams_hermitian Y) (leftGrams_hermitian Z) ht
    exact common_gram_unitary_lifts_flavor Y Z U hU
  · rintro ⟨g, rfl⟩ w _hw
    exact (flavor_trace_word_invariant g Y w).symm

theorem three_generation_seventeen_traces_iff_full_flavor_orbit
    (Y Z : YukawaPair (Fin 3)) :
    TraceWordsEqual (leftGrams Y) (leftGrams Z) 17 ↔
      ∃ g : FlavorGroup (Fin 3), g • Y=Z :=
  finite_mixed_traces_iff_full_flavor_orbit 3 (by omega) Y Z

end AASCKleinGordon.StructuralSM.Flavor
