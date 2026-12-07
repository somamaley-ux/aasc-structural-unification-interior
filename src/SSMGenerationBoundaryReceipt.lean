import SSMGenerationChargedInventory
import SSMGenerationNeutralPropagation

/-! Actual typed charged-lepton endpoint readouts of the one neutral unitary
kernel, retaining the source's positive energy and propagation parameter domains.
This is the finite matrix boundary receipt, not the full generated-use Kernel. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem lineProjector_complete : (∑ i : I, lineProjector i) = 1 := by
  ext j k
  by_cases h : j = k
  · subst k
    simp [lineProjector, Matrix.single, Matrix.one_apply, Matrix.sum_apply]
  · simp only [Matrix.sum_apply]
    rw [Matrix.one_apply, if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · subst i; simp [lineProjector, Matrix.single, h]
    · simp [lineProjector, Matrix.single, hi]

theorem leptonEndpoint_complete :
    (∑ i : I, (leptonEndpointEquiv i).projector) = 1 := by
  simpa using lineProjector_complete (I := I)

theorem lineProjector_orthogonal {i j : I} (h : i ≠ j) :
    lineProjector i * lineProjector j = 0 := by
  exact Matrix.single_mul_single_of_ne (1 : ℂ) i i j h 1

theorem lineProjector_pair_mixed_readout (B C : Matrix I I ℂ) (i j : I) :
    (lineProjector i * B * lineProjector j * C).trace = B i j * C j i := by
  rw [lineProjector, lineProjector, Matrix.single_mul_mul_single, Matrix.trace_single_mul]
  simp

noncomputable def neutralTransferProbability (t : ℝ) (i j : I) : ℝ := ‖neutralFlow t j i‖ ^ 2

theorem neutralTransferProbability_readout (t : ℝ) (i j : I) :
    ((leptonEndpointEquiv j).projector * neutralFlow t *
      (leptonEndpointEquiv i).projector * star (neutralFlow t)).trace =
      (neutralTransferProbability t i j : ℂ) := by
  rw [leptonEndpointEquiv_projector, leptonEndpointEquiv_projector,
    lineProjector_pair_mixed_readout]
  change neutralFlow t j i * star (neutralFlow t j i) = _
  simpa [neutralTransferProbability, Complex.star_def, Complex.normSq_eq_norm_sq] using
    Complex.mul_conj (neutralFlow t j i)

theorem neutralTransferProbability_nonneg (t : ℝ) (i j : I) :
    0 ≤ neutralTransferProbability t i j := sq_nonneg _

theorem neutralTransferProbability_common_positive :
    ∃ t : ℝ, 0 < t ∧ ∀ i j : I, i ≠ j → 0 < neutralTransferProbability t i j := by
  obtain ⟨t, ht, hp⟩ := neutralFlow_common_positive_transfer (I := I)
  refine ⟨t, ht, fun i j hij => ?_⟩
  exact sq_pos_of_pos (norm_pos_iff.mpr (hp j i hij.symm))

noncomputable def boundaryTime (μ L E : ℝ) : ℝ := μ ^ 2 * L / (2 * E)

theorem neutralBoundary_positive_transfer (μ E : ℝ) (hμ : 0 < μ) (hE : 0 < E) :
    ∃ L : ℝ, 0 < L ∧ ∀ i j : I, i ≠ j →
      0 < neutralTransferProbability (boundaryTime μ L E) i j := by
  obtain ⟨t, ht, hp⟩ := neutralTransferProbability_common_positive (I := I)
  refine ⟨2 * E * t / μ ^ 2, by positivity, ?_⟩
  have heq : boundaryTime μ (2 * E * t / μ ^ 2) E = t := by
    unfold boundaryTime
    field_simp
  rw [heq]
  exact hp

end AASCKleinGordon.StructuralSM.GenerationPacket
