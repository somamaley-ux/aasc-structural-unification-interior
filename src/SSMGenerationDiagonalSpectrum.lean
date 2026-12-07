import SSMGenerationChargedInventory

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem realDiagonal_hermitian (d : I → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  change star (fun i => (d i : ℂ)) = (fun i => (d i : ℂ))
  funext i
  simp

theorem realDiagonal_eigenvector_coordinate (d : I → ℝ) {μ : ℝ} {v : I → ℂ}
    (hv : v ≠ 0) (he : Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ v = (μ : ℂ) • v) :
    ∃ k, v k ≠ 0 ∧ d k = μ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  refine ⟨k, hk, ?_⟩
  have hh := congrFun he k
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hh
  apply Complex.ofReal_injective
  have hm : ((d k : ℂ) - (μ : ℂ)) * v k = 0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hk)

theorem realDiagonal_simpleSpectrum (d : I → ℝ) (hd : Function.Injective d) :
    Function.Injective (realDiagonal_hermitian d).eigenvalues := by
  let hH := realDiagonal_hermitian d
  let b := hH.eigenvectorBasis
  have hene (i : I) : (⇑(b i) : I → ℂ) ≠ 0 := by
    simpa using (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero i)
  have he (i : I) : Matrix.diagonal (fun k => (d k : ℂ)) *ᵥ ⇑(b i) =
      (hH.eigenvalues i : ℂ) • ⇑(b i) := by
    simpa only [Complex.real_smul] using hH.mulVec_eigenvectorBasis i
  intro i j hij
  by_contra hne
  obtain ⟨k, hik, hk⟩ := realDiagonal_eigenvector_coordinate d (hene i) (he i)
  let w : EuclideanSpace ℂ I := (b j k) • b i - (b i k) • b j
  have hwe : Matrix.diagonal (fun k => (d k : ℂ)) *ᵥ ⇑w = (hH.eigenvalues i : ℂ) • ⇑w := by
    simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, he, ← hij, smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hwk : (⇑w : I → ℂ) k = 0 := by simp [w, mul_comm]
  have hw0 : (⇑w : I → ℂ) = 0 := by
    by_contra hwne
    obtain ⟨l, hl, hld⟩ := realDiagonal_eigenvector_coordinate d hwne hwe
    have hlk : l = k := hd (hld.trans hk.symm)
    exact hl (hlk ▸ hwk)
  have hw : w = 0 := (WithLp.ofLp_eq_zero 2).mp hw0
  have hc := congrArg (fun x => b.repr x j) hw
  have hz : b i k = 0 := by simpa [w, hne, Ne.symm hne] using hc
  exact hik hz

theorem upResponse_simpleSpectrum :
    Function.Injective (realDiagonal_hermitian (upEigenvalue (I := I))).eigenvalues :=
  realDiagonal_simpleSpectrum _ upEigenvalue_injective

theorem leptonResponse_simpleSpectrum :
    Function.Injective (realDiagonal_hermitian (leptonEigenvalue (I := I))).eigenvalues :=
  realDiagonal_simpleSpectrum _ leptonEigenvalue_injective

end AASCKleinGordon.StructuralSM.GenerationPacket
