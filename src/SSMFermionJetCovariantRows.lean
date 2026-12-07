import SSMFermionJetKinetic
import SSMGradedGaugeFamilyBilinear

/-! Finite matrix algebra of the genuine first-jet connection rule D=d-iA.
The correction C is retained as a first-derivative operand. These lemmas
prove the polynomial square; they do not identify arbitrary R,C with a
physical gauge function, which is a separate actual representation step. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u v
variable {K : Type u} [Fintype K] {V : Type v} [Ring V] [Algebra ℂ V]

def fermionRowApply (R : Matrix K K ℂ) (x : K → V) : K → V :=
  fun i => ∑ j,R i j • x j

theorem fermion_row_add (R S : Matrix K K ℂ) (x : K → V) :
    fermionRowApply (R+S) x=fermionRowApply R x+fermionRowApply S x := by
  funext i
  simp [fermionRowApply,add_smul,Finset.sum_add_distrib]

theorem fermion_row_value_add (R : Matrix K K ℂ) (x y : K → V) :
    fermionRowApply R (x+y)=fermionRowApply R x+fermionRowApply R y := by
  funext i
  simp [fermionRowApply,smul_add,Finset.sum_add_distrib]

theorem fermion_row_smul (z : ℂ) (R : Matrix K K ℂ) (x : K → V) :
    fermionRowApply (z • R) x=z • fermionRowApply R x := by
  funext i
  simp [fermionRowApply,Finset.smul_sum,smul_smul]

theorem fermion_row_value_smul (z : ℂ) (R : Matrix K K ℂ) (x : K → V) :
    fermionRowApply R (z • x)=z • fermionRowApply R x := by
  funext i
  simp only [fermionRowApply,Pi.smul_apply,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem fermion_row_multiply (R S : Matrix K K ℂ) (x : K → V) :
    fermionRowApply (R*S) x=fermionRowApply R (fermionRowApply S x) := by
  funext i
  simp only [fermionRowApply,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

variable [DecidableEq K]
theorem fermion_row_one (x : K → V) : fermionRowApply (1 : Matrix K K ℂ) x=x := by
  funext i
  simp [fermionRowApply,Matrix.one_apply]

def fermionTransformedPotential (R S C A : Matrix K K ℂ) : Matrix K K ℂ :=
  R*A*S-Complex.I • (C*S)

theorem fermion_connection_first_matrix_square (R S C A : Matrix K K ℂ)
    (inverse : S*R=1) :
    C+(-Complex.I) • (fermionTransformedPotential R S C A*R)=
      (-Complex.I) • (R*A) := by
  unfold fermionTransformedPotential
  rw [sub_mul,smul_mul_assoc,mul_assoc _ S R,mul_assoc _ S R,inverse,mul_one,mul_one,
    smul_sub,smul_smul]
  have phase : (-Complex.I)*Complex.I=1 := by rw [neg_mul,Complex.I_mul_I];ring
  rw [phase,one_smul]
  abel

theorem fermion_covariant_first_row_square (R S C A : Matrix K K ℂ)
    (inverse : S*R=1) (value derivative : K → V) :
    fermionRowApply R derivative+fermionRowApply C value+
        (-Complex.I) • fermionRowApply (fermionTransformedPotential R S C A) (fermionRowApply R value)=
      fermionRowApply R (derivative+(-Complex.I) • fermionRowApply A value) := by
  rw [← fermion_row_multiply,← fermion_row_smul,add_assoc,← fermion_row_add,
    fermion_connection_first_matrix_square R S C A inverse,
    fermion_row_smul,fermion_row_value_add,fermion_row_value_smul,fermion_row_multiply]

/-- Unitary cancellation in the whole ordered odd-product polynomial;
there is no evaluation of an exterior algebra into scalars here. -/
theorem fermion_unitary_bilinear_square (R : Matrix K K ℂ)
    (unitary : R.conjTranspose*R=1) (bar value : K → V) :
    (∑ i,fermionRowApply (R.map star) bar i*fermionRowApply R value i)=
      ∑ i,bar i*value i := by
  have h := family_bilinear_row_substitution K (R.map star) (1 : Matrix K K ℂ) R bar value
  simp only [Matrix.mul_one,show (R.map star).transpose=R.conjTranspose from rfl,unitary] at h
  simpa [fermionRowApply,Matrix.one_apply] using h

end AASCKleinGordon.StructuralSM.GradedGauge
