import SSMGenerationUniformPacket

/-! The exact all-finite law-only neutral response N=diag(1,...,n)+11ᵀ
of Primitive generation Theorem 4.2. Positivity and simple spectrum are
constructed; propagation and the physical endpoint receipt are separate. -/

namespace AASCKleinGordon.StructuralSM.GenerationPacket

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def neutralResponse : Matrix I I ℂ :=
  Matrix.diagonal (fun i => (occurrenceNumber i : ℂ)) +
    Matrix.vecMulVec (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))

theorem neutralResponse_posDef : (neutralResponse (I := I)).PosDef := by
  apply Matrix.PosDef.add_posSemidef
  · apply Matrix.PosDef.diagonal
    intro i
    have hp : (0 : ℝ) < occurrenceNumber i := lt_of_lt_of_le zero_lt_one (occurrenceNumber_one_le i)
    exact_mod_cast hp
  · have hs : star (fun _ : I => (1 : ℂ)) = (fun _ : I => (1 : ℂ)) := by
      funext i; simp
    simpa only [hs] using Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℂ))

theorem neutralResponse_row (v : I → ℂ) (i : I) :
    (neutralResponse *ᵥ v) i = (occurrenceNumber i : ℂ) * v i + ∑ j, v j := by
  simp [neutralResponse, Matrix.add_mulVec, Matrix.mulVec_diagonal,
    Matrix.vecMulVec_mulVec, dotProduct]

theorem occurrenceNumber_injective : Function.Injective (occurrenceNumber (I := I)) := by
  intro i j hij
  by_contra hne
  have := occurrenceNumber_gap hne
  rw [hij, sub_self, abs_zero] at this
  linarith

/-- The sum coordinate is injective on each actual eigenspace of N. This proves
simplicity without assuming the secular equation or an eigenvalue certificate. -/
theorem neutralResponse_eigenvector_zero_of_sum {μ : ℂ} {v : I → ℂ}
    (he : neutralResponse *ᵥ v = μ • v) (hs : ∑ j, v j = 0) : v = 0 := by
  have hrow (j : I) : ((occurrenceNumber j : ℂ) - μ) * v j = 0 := by
    have hh := congrFun he j
    rw [neutralResponse_row] at hh
    simp only [Pi.smul_apply, smul_eq_mul, hs, add_zero] at hh
    linear_combination hh
  by_contra hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    simpa only [funext_iff, Pi.zero_apply, not_forall] using hv
  have hμ : (occurrenceNumber i : ℂ) = μ :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hrow i)).resolve_right hi)
  have hvj (j : I) (hji : j ≠ i) : v j = 0 := by
    apply (mul_eq_zero.mp (hrow j)).resolve_left
    intro h
    have hr : occurrenceNumber j = occurrenceNumber i := by
      apply Complex.ofReal_injective
      exact (sub_eq_zero.mp h).trans hμ.symm
    exact hji (occurrenceNumber_injective hr)
  have hsum : ∑ j, v j = v i := by
    apply Finset.sum_eq_single i
    · intro j _ hji; exact hvj j hji
    · simp
  exact hi (hsum.symm.trans hs)

theorem neutralResponse_simpleSpectrum :
    Function.Injective (neutralResponse_posDef (I := I)).isHermitian.eigenvalues := by
  let hH := (neutralResponse_posDef (I := I)).isHermitian
  let b := hH.eigenvectorBasis
  have he (i : I) : neutralResponse *ᵥ ⇑(b i) =
      (hH.eigenvalues i : ℂ) • ⇑(b i) := by
    simpa only [Complex.real_smul] using hH.mulVec_eigenvectorBasis i
  have hsum (i : I) : (∑ k, b i k) ≠ 0 := by
    intro hs
    have hz := neutralResponse_eigenvector_zero_of_sum (he i) hs
    exact b.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp hz)
  intro i j hij
  by_contra hne
  let w : EuclideanSpace ℂ I := (∑ k, b j k) • b i - (∑ k, b i k) • b j
  have hwe : neutralResponse *ᵥ ⇑w = (hH.eigenvalues i : ℂ) • ⇑w := by
    simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, he, ← hij, smul_sub, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hws : ∑ k, (⇑w : I → ℂ) k = 0 := by
    simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hw : w = 0 := (WithLp.ofLp_eq_zero 2).mp
    (neutralResponse_eigenvector_zero_of_sum hwe hws)
  have hc := congrArg (fun x => b.repr x j) hw
  have hz : ∑ k, b i k = 0 := by
    simpa [w, hne, Ne.symm hne] using hc
  exact hsum i hz

noncomputable def neutralMassFactor : Matrix I I ℂ := CFC.sqrt neutralResponse

theorem neutralMassFactor_receipt :
    neutralMassFactor (I := I) * star neutralMassFactor = neutralResponse := by
  have hs : star (CFC.sqrt (neutralResponse (I := I))) = CFC.sqrt neutralResponse :=
    (CFC.sqrt_nonneg (neutralResponse (I := I))).isSelfAdjoint
  unfold neutralMassFactor
  rw [hs]
  exact CFC.sqrt_mul_sqrt_self _ (neutralResponse_posDef (I := I)).posSemidef.nonneg

@[simp] theorem neutralResponse_off {i j : I} (h : i ≠ j) :
    neutralResponse i j = 1 := by
  simp [neutralResponse, Matrix.diagonal, h, Matrix.vecMulVec_apply]

end AASCKleinGordon.StructuralSM.GenerationPacket
