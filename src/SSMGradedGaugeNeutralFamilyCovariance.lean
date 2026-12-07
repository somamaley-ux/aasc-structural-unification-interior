import SSMGradedGaugeNeutralFamilySubstitution
import SSMGenerationLinkedNeutralBasis

/-! Actual same-field covariance for the original Majorana family congruence.
Both the generator substitution and its polynomial image are constructed;
the matrix reexpression is not used as a field-preservation certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem sum_four_transpose {A : Type*} [AddCommMonoid A] (f : I → I → I → I → A) :
    (∑ i : I,∑ j : I,∑ p : I,∑ q : I,f i j p q)=
      ∑ p : I,∑ q : I,∑ i : I,∑ j : I,f i j p q := by
  calc
    _=∑ i : I,∑ p : I,∑ j : I,∑ q : I,f i j p q := by
      apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
    _=∑ p : I,∑ i : I,∑ j : I,∑ q : I,f i j p q := Finset.sum_comm
    _=∑ p : I,∑ q : I,∑ i : I,∑ j : I,f i j p q := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _=∑ i : I,∑ q : I,∑ j : I,f i j p q := by
          apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
        _=_ := Finset.sum_comm

theorem neutral_family_matrix_entry (U κ : Matrix I I ℂ) (p q : I) :
    (U.transpose*κ*U) p q=∑ i : I,∑ j : I,κ i j*U i p*U j q := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem neutral_weinberg_family_substitution (U κ : Matrix I I ℂ) :
    leptonFamilyLawMap I U (neutralWeinbergOperation I κ)=
      neutralWeinbergOperation I (U.transpose*κ*U) := by
  unfold neutralWeinbergOperation
  rw [lepton_family_complex_smul]
  apply congrArg (fun x : ChargedSM.LawAlgebra I => (1/2:ℂ) • x)
  simp only [map_sum,lepton_family_complex_smul,lepton_family_neutral_pair,Finset.smul_sum,smul_smul]
  rw [sum_four_transpose]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [neutral_family_matrix_entry,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

variable [DecidableEq I]

def originalKappaRebase (U : unitary (Matrix I I ℂ)) (κ : Matrix I I ℂ) : Matrix I I ℂ :=
  (star (U : Matrix I I ℂ)).transpose*κ*star (U : Matrix I I ℂ)

theorem neutral_family_unitary_cancellation (U : unitary (Matrix I I ℂ)) (κ : Matrix I I ℂ) :
    (U : Matrix I I ℂ).transpose*originalKappaRebase I U κ*(U : Matrix I I ℂ)=κ := by
  unfold originalKappaRebase
  have h := Unitary.coe_star_mul_self U
  calc
    _=((star (U : Matrix I I ℂ)*(U : Matrix I I ℂ)).transpose)*κ*
        (star (U : Matrix I I ℂ)*(U : Matrix I I ℂ)) := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _=κ := by rw [h,Matrix.transpose_one,one_mul,mul_one]

theorem original_neutral_field_family_square (U : unitary (Matrix I I ℂ)) (κ : Matrix I I ℂ) :
    leptonFamilyLawMap I (U : Matrix I I ℂ)
      (neutralWeinbergOperation I (originalKappaRebase I U κ))=
        neutralWeinbergOperation I κ := by
  rw [neutral_weinberg_family_substitution,neutral_family_unitary_cancellation]

theorem generated_neutral_original_basis_square
    (F : GenerationPacket.OriginalFamilyBasis I) (μ v : ℝ) :
    leptonFamilyLawMap I (F.leptonLeft : Matrix I I ℂ)
      (neutralWeinbergOperation I (GenerationPacket.transformedWeinbergTensor F μ v))=
        neutralWeinbergOperation I (GenerationPacket.neutralWeinbergTensor μ v) := by
  rw [GenerationPacket.transformedWeinbergTensor_congruence]
  exact original_neutral_field_family_square I F.leptonLeft _

end AASCKleinGordon.StructuralSM.GradedGauge
