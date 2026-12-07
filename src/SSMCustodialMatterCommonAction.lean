import SSMCustodialMatterFirstJetAction
import SSMCustodialMatterWeightedDetector
import SSMCommonBosonicJetWholeAction
import SSMCommonBosonicJetEvenEvaluation

/-! Constructed SAME common even/odd jet action of the constant custodial
right group. No custodial element is identified with an SM gauge element. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge CustodialScalar BosonicJet CommonBosonicJet
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]

def rightCommonAction (R : SU2) : CommonJetLaw I ≃ₐ[ℂ] CommonJetLaw I :=
  Algebra.TensorProduct.congr (evenFirstAction (evenRightFree R) (fun _ => 0))
    (exteriorAut (fermionJetFirstEquiv ℂ (OddIndex I) (oddRightFree I R) (fun _ => 0)))

theorem actual_right_common_tensor_old_square (R : SU2) (x : FermionJetTensorLaw I) :
    rightCommonAction I R (commonTensorInclude I x)=
      commonTensorInclude I (rightFirstTensor I R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    change evenFirstAction _ (fun _ => 0) (oldEvenInclude p) ⊗ₜ[ℂ] exteriorAut _ z=
      oldEvenInclude (polynomialAut _ p) ⊗ₜ[ℂ] exteriorAut _ z
    rw [actual_even_first_old_coefficient_square]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem actual_right_common_fermion_law_square (R : SU2) (x : FermionJetLaw I) :
    rightCommonAction I R (commonFermionLawInclude I x)=
      commonFermionLawInclude I (rightFirstLaw I R x) := by
  unfold commonFermionLawInclude
  simp only [AlgHom.comp_apply,AlgEquiv.toAlgHom_eq_coe]
  rw [actual_right_common_tensor_old_square]
  exact congrArg (commonTensorInclude I) (actual_right_first_tensor_square I R x).symm

theorem actual_right_common_original_law_square (R : SU2) (x : ChargedSM.LawAlgebra I) :
    rightCommonAction I R (commonFermionLawInclude I (fermionJetLawInclude I x))=
      commonFermionLawInclude I (fermionJetLawInclude I (wholeRetainedRight I R x)) := by
  rw [actual_right_common_fermion_law_square,actual_right_first_original_square]

omit [Fintype I] in
theorem actual_right_even_values (R : SU2) (x : HiggsProfile) :
    transformedEvenValues (evenRightFree R) x=profileRight R⁻¹ x := by
  funext k
  change weightedProfile x (freeCoordinateDualRepresentation ChargedSM.EvenIndex
    evenRightProfileHom R (Finsupp.single k 1))=_
  rw [actual_weighted_dual_pairing]
  simp [weightedProfile]
  rfl

omit [Fintype I] in
theorem actual_right_even_derivatives (R : SU2) (x : HiggsProfile)
    (dx : Fin 4 → HiggsProfile) :
    transformedEvenDerivatives (evenRightFree R) (fun _ => 0) x dx=
      fun mu => profileRight R⁻¹ (dx mu) := by
  funext mu k
  change transformedEvenValues (evenRightFree R) (dx mu) k+
    evenLinearRead x ((0 : (ChargedSM.EvenIndex →₀ ℂ) →ₗ[ℂ] _) (Finsupp.single k 1))=_
  rw [LinearMap.zero_apply,map_zero,add_zero,actual_right_even_values]

omit [Fintype I] in
theorem actual_right_entire_physical_even_evaluation (R : SU2)
    (H : Higgs) (dH : Fin 4 → Higgs) (P : HiggsJetPolynomial) :
    sameJetEvaluation (realProfile H) (fun mu => realProfile (dH mu))
      (evenFirstAction (evenRightFree R) (fun _ => 0) P)=
      sameJetEvaluation (realProfile (action 1 R⁻¹ H))
        (fun mu => realProfile (action 1 R⁻¹ (dH mu))) P := by
  rw [actual_entire_even_evaluation_square,actual_right_even_values,actual_right_even_derivatives,
    actual_same_higgs_profile_action]
  have hd : (fun mu => profileRight R⁻¹ (realProfile (dH mu)))=
      fun mu => realProfile (action 1 R⁻¹ (dH mu)) := by
    funext mu
    exact actual_same_higgs_profile_action R⁻¹ (dH mu)
  rw [hd]

end AASCKleinGordon.StructuralSM.CustodialMatter
