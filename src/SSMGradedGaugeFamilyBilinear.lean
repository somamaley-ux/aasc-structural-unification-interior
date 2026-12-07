import SSMGradedGaugeNeutralFamilyCovariance

/-! Exact finite row substitution identity, valid in an arbitrary complex
algebra. No scalar evaluation of an exterior generator is used. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem family_cross_matrix_entry (U Y V : Matrix I I ℂ) (p q : I) :
    (U.transpose*Y*V) p q=∑ i : I,∑ j : I,Y i j*U i p*V j q := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem family_bilinear_row_substitution {A : Type*} [Ring A] [Algebra ℂ A]
    (U Y V : Matrix I I ℂ) (x y : I → A) :
    (∑ i : I,∑ j : I,Y i j •
      ((∑ p : I,U i p • x p)*(∑ q : I,V j q • y q)))=
      ∑ p : I,∑ q : I,(U.transpose*Y*V) p q • (x p*y q) := by
  have hp (i j : I) :
      (∑ p : I,U i p • x p)*(∑ q : I,V j q • y q)=
        ∑ p : I,∑ q : I,(U i p*V j q) • (x p*y q) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [hp,Finset.smul_sum,smul_smul]
  rw [sum_four_transpose]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [family_cross_matrix_entry,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

end AASCKleinGordon.StructuralSM.GradedGauge
