import SSMGradedGaugeConjugateCovariance
import SSMGradedGaugeConjugateDual
import SSMSourceQualifiedPhysicalConjugateProfiles

/-! Genuine physical h.c. on the entire retained charged law algebra. Its
gauge commutation is derived from the actual physical representations, not
supplied as an invariant-law certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open scoped TensorProduct
universe u
variable (I : Type u)

def actualTensorHc : ChargedTensorAlgebra I →ₛₗ[starRingEnd ℂ] ChargedTensorAlgebra I :=
  tensorHc evenConjugateIndex (oddConjugateIndex I)

theorem actual_tensor_hc_involutive : Function.Involutive (actualTensorHc I) :=
  tensor_hc_involutive _ _ evenConjugateIndex_involutive (oddConjugateIndex_involutive I)

theorem actual_tensor_hc_gauge_commutes [Fintype I] (g : ActualGauge.SMGroup) (x : ChargedTensorAlgebra I) :
    actualTensorHc I (actualGradedAction I g x)=actualGradedAction I g (actualTensorHc I x) := by
  classical
  apply tensor_hc_aut_commutes
  · intro x
    exact conjugate_free_dual_commutes physicalEvenRepresentation evenConjugateIndex
      evenConjugateIndex_involutive actual_even_conjugate_profile_commutes g x
  · intro x
    exact conjugate_free_dual_commutes (physicalOddRepresentation I) (oddConjugateIndex I)
      (oddConjugateIndex_involutive I) (actual_odd_conjugate_profile_commutes I) g x

def actualRetainedHc (x : ChargedSM.LawAlgebra I) : ChargedSM.LawAlgebra I :=
  (chargedTensorEquiv I).symm (actualTensorHc I (chargedTensorEquiv I x))

theorem actual_retained_hc_square (x : ChargedSM.LawAlgebra I) :
    chargedTensorEquiv I (actualRetainedHc I x)=actualTensorHc I (chargedTensorEquiv I x) := by
  simp [actualRetainedHc]

@[simp] theorem actual_retained_hc_add (x y : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (x+y)=actualRetainedHc I x+actualRetainedHc I y := by
  simp only [actualRetainedHc,map_add]

@[simp] theorem actual_retained_hc_smul (c : ℂ) (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (c • x)=star c • actualRetainedHc I x := by
  simp only [actualRetainedHc,map_smulₛₗ]
  rfl

def actualRetainedHcSemilinear : ChargedSM.LawAlgebra I →ₛₗ[starRingEnd ℂ]
    ChargedSM.LawAlgebra I where
  toFun := actualRetainedHc I
  map_add' := actual_retained_hc_add I
  map_smul' := actual_retained_hc_smul I

@[simp] theorem actual_retained_hc_zero : actualRetainedHc I 0=0 :=
  (actualRetainedHcSemilinear I).map_zero

theorem actual_retained_hc_sum {K : Type*} (s : Finset K) (f : K → ChargedSM.LawAlgebra I) :
    actualRetainedHc I (∑ k ∈ s,f k)=∑ k ∈ s,actualRetainedHc I (f k) :=
  map_sum (actualRetainedHcSemilinear I) f s

theorem actual_retained_hc_mul (x y : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (x*y)=actualRetainedHc I y*actualRetainedHc I x := by
  simp only [actualRetainedHc,map_mul]
  rw [show actualTensorHc I ((chargedTensorEquiv I x)*(chargedTensorEquiv I y))=
      actualTensorHc I (chargedTensorEquiv I y)*actualTensorHc I (chargedTensorEquiv I x)
      from tensor_hc_mul _ _ _ _]
  rw [map_mul]

theorem actual_retained_hc_involutive : Function.Involutive (actualRetainedHc I) := by
  intro x
  simp only [actualRetainedHc,AlgEquiv.apply_symm_apply]
  rw [(actual_tensor_hc_involutive I) (chargedTensorEquiv I x)]
  exact (chargedTensorEquiv I).symm_apply_apply x

theorem actual_retained_hc_gauge_commutes [Fintype I] (g : ActualGauge.SMGroup) (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (actualRetainedLawAction I g x)=
      actualRetainedLawAction I g (actualRetainedHc I x) := by
  apply (chargedTensorEquiv I).injective
  rw [actual_retained_hc_square,actual_retained_law_action_square,
    actual_tensor_hc_gauge_commutes,actual_retained_law_action_square,actual_retained_hc_square]

theorem charged_tensor_coefficient_square (p : ChargedSM.EvenPolynomial) :
    chargedTensorEquiv I (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) p)=
      p ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ)) := by
  exact exterior_tensor_coefficient ChargedSM.EvenPolynomial (OddIndex I) p

theorem charged_tensor_odd_square (k : OddIndex I) :
    chargedTensorEquiv I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      (1 : ChargedSM.EvenPolynomial) ⊗ₜ[ℂ] ChargedPolynomial.odd ℂ k := by
  exact exterior_tensor_odd ChargedSM.EvenPolynomial (OddIndex I) k

theorem actual_retained_hc_coefficient (p : ChargedSM.EvenPolynomial) :
    actualRetainedHc I (algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I) p)=
      algebraMap ChargedSM.EvenPolynomial (ChargedSM.LawAlgebra I)
        (polynomialHc evenConjugateIndex p) := by
  apply (chargedTensorEquiv I).injective
  rw [actual_retained_hc_square,charged_tensor_coefficient_square,charged_tensor_coefficient_square]
  have h1 : exteriorHc (oddConjugateIndex I) (1 : ExteriorAlgebra ℂ (OddIndex I →₀ ℂ))=1 := by
    simpa using exterior_hc_algebraMap (oddConjugateIndex I) 1
  exact congrArg (fun y => polynomialHc evenConjugateIndex p ⊗ₜ[ℂ] y) h1

theorem actual_retained_hc_odd (k : OddIndex I) :
    actualRetainedHc I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      ChargedPolynomial.odd ChargedSM.EvenPolynomial (oddConjugateIndex I k) := by
  apply (chargedTensorEquiv I).injective
  rw [actual_retained_hc_square,charged_tensor_odd_square,charged_tensor_odd_square]
  change polynomialHc evenConjugateIndex 1 ⊗ₜ[ℂ]
    exteriorHc (oddConjugateIndex I) (ChargedPolynomial.odd ℂ k)=_
  rw [map_one,exterior_hc_odd]

theorem actual_retained_hc_coefficient_smul (p : ChargedSM.EvenPolynomial)
    (x : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (p • x)=polynomialHc evenConjugateIndex p • actualRetainedHc I x := by
  rw [Algebra.smul_def,actual_retained_hc_mul,actual_retained_hc_coefficient,Algebra.smul_def]
  exact (Algebra.commutes (polynomialHc evenConjugateIndex p) (actualRetainedHc I x)).symm

end AASCKleinGordon.StructuralSM.GradedGauge
