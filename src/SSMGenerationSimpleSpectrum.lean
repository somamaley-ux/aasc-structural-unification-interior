import SSMGenerationPhaseResponse

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem separated_discs_unique (d : I → ℝ) (r : ℝ)
    (hsep : ∀ i j, i ≠ j → 2 * r < |d i - d j|)
    {μ : ℝ} {i j : I} (hi : |d i - μ| ≤ r) (hj : |d j - μ| ≤ r) : i = j := by
  by_contra hij
  have htri : |d i - d j| ≤ |d i - μ| + |d j - μ| := by
    simpa [abs_sub_comm] using abs_sub_le (d i) μ (d j)
  linarith [hsep i j hij]

/-- Every nonzero eigenvector at a given eigenvalue has a nonzero coordinate at
the same uniquely determined Gershgorin row. No spectral multiplicity is assumed. -/
theorem phaseResponse_eigenvector_coordinate (z : EdgePhases I) (d : I → ℝ)
    (hsep : ∀ i j, i ≠ j →
      2 * ((Fintype.card I - 1 : ℕ) : ℝ) < |d i - d j|)
    {μ : ℝ} {k : I} (hk : |d k - μ| ≤ ((Fintype.card I - 1 : ℕ) : ℝ))
    {v : I → ℂ} (hv : v ≠ 0)
    (he : phaseResponse z d *ᵥ v = (μ : ℂ) • v) : v k ≠ 0 := by
  obtain ⟨j, hj, hb⟩ := phaseResponse_eigenvalue_bound z d hv he
  have h : j = k := separated_discs_unique d _ hsep hb hk
  simpa [h] using hj

theorem phaseResponse_eigenvector_zero_of_coordinate (z : EdgePhases I) (d : I → ℝ)
    (hsep : ∀ i j, i ≠ j →
      2 * ((Fintype.card I - 1 : ℕ) : ℝ) < |d i - d j|)
    {μ : ℝ} {k : I} (hk : |d k - μ| ≤ ((Fintype.card I - 1 : ℕ) : ℝ))
    {v : I → ℂ} (he : phaseResponse z d *ᵥ v = (μ : ℂ) • v)
    (hv : v k = 0) : v = 0 := by
  by_contra h
  exact phaseResponse_eigenvector_coordinate z d hsep hk h he hv

/-- The actual Hermitian spectral eigenvalue family is injective: the constructed
response has simple spectrum uniformly in all allowed edge phases. -/
theorem phaseResponse_simpleSpectrum (z : EdgePhases I) (d : I → ℝ)
    (hsep : ∀ i j, i ≠ j →
      2 * ((Fintype.card I - 1 : ℕ) : ℝ) < |d i - d j|) :
    Function.Injective (phaseResponse_isHermitian z d).eigenvalues := by
  let hH := phaseResponse_isHermitian z d
  let b := hH.eigenvectorBasis
  have hene (i : I) : (⇑(b i) : I → ℂ) ≠ 0 := by
    simpa using (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero i)
  have he (i : I) : phaseResponse z d *ᵥ ⇑(b i) =
      (hH.eigenvalues i : ℂ) • ⇑(b i) := by
    simpa only [Complex.real_smul] using hH.mulVec_eigenvectorBasis i
  intro i j hij
  by_contra hne
  obtain ⟨k, hik, hk⟩ := phaseResponse_eigenvalue_bound z d (hene i) (he i)
  let w : EuclideanSpace ℂ I := (b j k) • b i - (b i k) • b j
  have hwe : phaseResponse z d *ᵥ ⇑w = (hH.eigenvalues i : ℂ) • ⇑w := by
    simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, he, ← hij, smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hwk : (⇑w : I → ℂ) k = 0 := by
    simp [w, mul_comm]
  have hw0 : (⇑w : I → ℂ) = 0 :=
    phaseResponse_eigenvector_zero_of_coordinate z d hsep hk hwe hwk
  have hw : w = 0 := (WithLp.ofLp_eq_zero 2).mp hw0
  have hcoord := congrArg (fun x => b.repr x j) hw
  have hik0 : b i k = 0 := by
    simpa [w, hne, Ne.symm hne] using hcoord
  exact hik hik0

end AASCKleinGordon.StructuralSM.GenerationPacket
