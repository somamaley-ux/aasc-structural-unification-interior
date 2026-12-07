import SSMGenerationNeutralResponse
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! One common unitary neutral propagation kernel and nonzero off-diagonal
transfer for all pairs at sufficiently small positive parameter. The actual
physical source/propagation/readout domains remain to be attached. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.Operator ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def neutralGenerator : Matrix I I ℂ := (-Complex.I) • neutralResponse

noncomputable def neutralFlow (t : ℝ) : Matrix I I ℂ :=
  NormedSpace.exp (t • neutralGenerator)

@[simp] theorem neutralFlow_zero : neutralFlow (I := I) 0 = 1 := by
  simp [neutralFlow]

theorem neutralGenerator_skew : neutralGenerator (I := I) ∈ skewAdjoint (Matrix I I ℂ) := by
  rw [skewAdjoint.mem_iff]
  change (neutralGenerator (I := I))ᴴ = -neutralGenerator
  rw [neutralGenerator, Matrix.conjTranspose_smul, (neutralResponse_posDef (I := I)).isHermitian.eq]
  simp

theorem neutralFlow_unitary (t : ℝ) : neutralFlow (I := I) t ∈ Matrix.unitaryGroup I ℂ := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  have hs := skewAdjoint.mem_iff.mp (neutralGenerator_skew (I := I))
  simp [star_smul, hs]

theorem neutralFlow_add (t u : ℝ) :
    neutralFlow (I := I) (t + u) = neutralFlow t * neutralFlow u := by
  unfold neutralFlow
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (neutralGenerator (I := I))).smul_left t).smul_right u)

noncomputable def matrixEntry (i j : I) : Matrix I I ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem matrixEntry_apply (i j : I) (M : Matrix I I ℂ) : matrixEntry i j M = M i j := rfl

theorem neutralFlow_derivative_zero :
    HasDerivAt (neutralFlow (I := I)) neutralGenerator 0 := by
  simpa [neutralFlow] using hasDerivAt_exp_smul_const (neutralGenerator (I := I)) (0 : ℝ)

theorem neutralFlow_entry_derivative_zero (i j : I) :
    HasDerivAt (fun t => neutralFlow (I := I) t i j) (neutralGenerator i j) 0 := by
  simpa [Function.comp_def] using
    (matrixEntry i j).hasFDerivAt.comp_hasDerivAt 0 (neutralFlow_derivative_zero (I := I))

theorem neutralFlow_off_nonzero_soon :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i j : I, i ≠ j → neutralFlow t i j ≠ 0 := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
  · have hg : neutralGenerator (I := I) i j ≠ 0 := by
      simp [neutralGenerator, Matrix.smul_apply, neutralResponse_off h]
    exact ((neutralFlow_entry_derivative_zero i j).eventually_ne hg).mono
      (fun _ ht _ => ht)

/-- All pairwise neutral channels are live simultaneously for an actual common
propagation parameter; the proof is uniform in the finite carrier. -/
theorem neutralFlow_common_positive_transfer :
    ∃ t : ℝ, 0 < t ∧ ∀ i j : I, i ≠ j → neutralFlow t i j ≠ 0 := by
  have ht := (neutralFlow_off_nonzero_soon (I := I)).filter_mono (nhdsGT_le_nhdsNE (0 : ℝ))
  obtain ⟨t, hprop, hpos⟩ := (ht.and self_mem_nhdsWithin).exists
  exact ⟨t, hpos, hprop⟩

end AASCKleinGordon.StructuralSM.GenerationPacket
