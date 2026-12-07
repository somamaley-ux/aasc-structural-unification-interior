import SSMCustodialMatterEvenProfile
import SSMGradedGaugeConjugateDual
import SSMGradedGaugeConjugateCovariance
import SSMSourceQualifiedPhysicalConjugateProfiles

/-! The computed Higgs profile action induces an actual old coefficient-ring
automorphism. Commutation with conjugate reversal is proved from SU2, not
received as a whole-law invariance premise. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open CustodialScalar GradedGauge

def evenRightProfileHom : SU2 →* (HiggsProfile ≃ₗ[ℂ] HiggsProfile) where
  toFun := profileRightEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact profileRight_one x
  map_mul' R S := by
    apply LinearEquiv.ext
    intro x
    exact (profileRight_comp R S x).symm

theorem actual_even_profile_hc_square (R : SU2) (x : HiggsProfile) :
    evenRightProfileHom R (fun k => star (x (evenConjugateIndex k)))=
      fun k => star (evenRightProfileHom R x (evenConjugateIndex k)) := by
  have h : (fun k => star (x (evenConjugateIndex k)))=profileConjugation x := by
    funext k
    rcases k with i | i <;> rfl
  rw [h]
  change profileRight R (profileConjugation x)=_
  rw [← actual_profile_conjugation_commutes]
  funext k
  rcases k with i | i <;> rfl

def evenRightFree (R : SU2) :
    (ChargedSM.EvenIndex →₀ ℂ) ≃ₗ[ℂ] (ChargedSM.EvenIndex →₀ ℂ) :=
  freeCoordinateDualRepresentation ChargedSM.EvenIndex evenRightProfileHom R

theorem actual_even_free_hc_square (R : SU2) (x : ChargedSM.EvenIndex →₀ ℂ) :
    conjugateFreeSwap evenConjugateIndex (evenRightFree R x)=
      evenRightFree R (conjugateFreeSwap evenConjugateIndex x) :=
  conjugate_free_dual_commutes evenRightProfileHom evenConjugateIndex
    evenConjugateIndex_involutive actual_even_profile_hc_square R x

def evenPolynomialRight (R : SU2) :
    ChargedSM.EvenPolynomial ≃ₐ[ℂ] ChargedSM.EvenPolynomial :=
  polynomialAut (evenRightFree R)

theorem actual_even_polynomial_hc_square (R : SU2) (p : ChargedSM.EvenPolynomial) :
    polynomialHc evenConjugateIndex (evenPolynomialRight R p)=
      evenPolynomialRight R (polynomialHc evenConjugateIndex p) :=
  polynomial_hc_aut_commutes evenConjugateIndex (evenRightFree R)
    (actual_even_free_hc_square R) p

end AASCKleinGordon.StructuralSM.CustodialMatter
