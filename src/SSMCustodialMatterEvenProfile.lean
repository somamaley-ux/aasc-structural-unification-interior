import SSMCustodialScalarAction
import SSMChargedSMOperations

/-! Complexification of the actual REAL right action on the same Higgs.
The four formal coordinates retain the old independent conjugate slots.
This is not a second Higgs or a received invariance certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open Matrix CustodialScalar

abbrev HiggsProfile := ChargedSM.EvenIndex → ℂ

def formalPhi (x : HiggsProfile) : TwoMatrix :=
  !![x (.inr 1), x (.inl 0); -x (.inr 0), x (.inl 1)]

def formalUnphi (M : TwoMatrix) : HiggsProfile
  | .inl i => M i 1
  | .inr i => if i=0 then -M 1 0 else M 0 0

theorem formalPhi_unphi (M : TwoMatrix) : formalPhi (formalUnphi M)=M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formalPhi,formalUnphi]

theorem formalUnphi_phi (x : HiggsProfile) : formalUnphi (formalPhi x)=x := by
  funext k
  rcases k with i | i <;> fin_cases i <;> simp [formalPhi,formalUnphi]

theorem formalPhi_injective : Function.Injective formalPhi :=
  Function.LeftInverse.injective formalUnphi_phi

def profileRight (R : SU2) (x : HiggsProfile) : HiggsProfile :=
  formalUnphi (formalPhi x*star R.val)

theorem formalPhi_profileRight (R : SU2) (x : HiggsProfile) :
    formalPhi (profileRight R x)=formalPhi x*star R.val :=
  formalPhi_unphi _

theorem profileRight_one (x : HiggsProfile) : profileRight 1 x=x := by
  apply formalPhi_injective
  rw [formalPhi_profileRight]
  simp

theorem profileRight_comp (R S : SU2) (x : HiggsProfile) :
    profileRight R (profileRight S x)=profileRight (R*S) x := by
  apply formalPhi_injective
  rw [formalPhi_profileRight,formalPhi_profileRight,formalPhi_profileRight]
  change (formalPhi x*star S.val)*star R.val=formalPhi x*star (R.val*S.val)
  rw [Matrix.star_mul,Matrix.mul_assoc]

theorem formalPhi_add (x y : HiggsProfile) : formalPhi (x+y)=formalPhi x+formalPhi y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formalPhi,add_comm]

theorem formalPhi_smul (z : ℂ) (x : HiggsProfile) : formalPhi (z • x)=z • formalPhi x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formalPhi]

def profileRightLinear (R : SU2) : HiggsProfile →ₗ[ℂ] HiggsProfile where
  toFun := profileRight R
  map_add' x y := by
    apply formalPhi_injective
    simp only [formalPhi_profileRight,formalPhi_add,Matrix.add_mul]
  map_smul' z x := by
    apply formalPhi_injective
    simp only [formalPhi_profileRight,formalPhi_smul,Matrix.smul_mul,RingHom.id_apply]

def profileRightEquiv (R : SU2) : HiggsProfile ≃ₗ[ℂ] HiggsProfile where
  toLinearMap := profileRightLinear R
  invFun := profileRight R⁻¹
  left_inv x := by
    change profileRight R⁻¹ (profileRight R x)=x
    rw [profileRight_comp]
    simpa using profileRight_one x
  right_inv x := by
    change profileRight R (profileRight R⁻¹ x)=x
    rw [profileRight_comp]
    simpa using profileRight_one x

def realProfile (H : Higgs) : HiggsProfile
  | .inl i => if i=0 then H.1 else H.2
  | .inr i => star (if i=0 then H.1 else H.2)

theorem formalPhi_realProfile (H : Higgs) : formalPhi (realProfile H)=phi H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formalPhi,realProfile,phi]

theorem actual_same_higgs_profile_action (R : SU2) (H : Higgs) :
    profileRight R (realProfile H)=realProfile (action 1 R H) := by
  apply formalPhi_injective
  rw [formalPhi_profileRight,formalPhi_realProfile,formalPhi_realProfile,action_matrix]
  simp

def profileConjugation (x : HiggsProfile) : HiggsProfile
  | .inl i => star (x (.inr i))
  | .inr i => star (x (.inl i))

theorem profileConjugation_involutive (x : HiggsProfile) :
    profileConjugation (profileConjugation x)=x := by
  funext k
  rcases k with i | i <;> simp [profileConjugation]

theorem actual_profile_conjugation_commutes (R : SU2) (x : HiggsProfile) :
    profileConjugation (profileRight R x)=profileRight R (profileConjugation x) := by
  obtain ⟨h11,h10⟩ := su2_entries R
  funext k
  rcases k with i | i <;> fin_cases i <;>
    simp [profileConjugation,profileRight,formalUnphi,formalPhi,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,h11,h10] <;> ring

end AASCKleinGordon.StructuralSM.CustodialMatter
