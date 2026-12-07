import SSMCustodialMatterTensorDetector
import SSMCustodialMatterCoefficientDetectors
import SSMCustodialMatterAlignedLaw

/-! Concrete reflection from the full ORIGINAL exterior polynomial into
actual nilpotent coefficient readers. This supplies the missing direction;
scalar-reader invariance is not assumed as an endpoint certificate. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge ChargedPolynomial CustodialScalar
open scoped TensorProduct
universe u

theorem actual_weighted_monomial_read {E O : Type*} (H : E → ℂ) (x y : O → ℂ)
    (e : E) (a b : O) :
    weightedTensorRead H x y
      (gradedMonomialTrilinear (Finsupp.single e 1) (Finsupp.single a 1) (Finsupp.single b 1))=
        H e*(x a*y b-y a*x b) := by
  change weightedTensorRead H x y
    (polynomialLinear (Finsupp.single e 1) ⊗ₜ[ℂ] (odd ℂ a*odd ℂ b))=_
  rw [actual_weighted_tensor_read,actual_polynomial_linear_evaluation,map_mul,
    actual_weighted_generator,actual_weighted_generator,actual_creation_pair_read]
  simp [weightedProfile]

theorem actual_weighted_finite_tensor_read {E O : Type*} [Fintype E] [Fintype O]
    (C : TripleIndex E O → ℂ) (H : E → ℂ) (x y : O → ℂ) :
    weightedTensorRead H x y (finiteTensorImage gradedMonomialTrilinear C)=
      coefficientEvaluation C H x y-coefficientEvaluation C H y x := by
  unfold finiteTensorImage
  simp_rw [map_sum,map_smul,actual_weighted_monomial_read,smul_eq_mul]
  unfold coefficientEvaluation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq _
attribute [local irreducible] chargedComponentFormula profileRight oddRight

theorem actual_charged_weighted_read (Y : ChargedSM.YukawaParameters I)
    (H : HiggsProfile) (x y : OddIndex I → ℂ) :
    weightedTensorRead H x y (chargedTensorEquiv I (ChargedSM.chargedOperation I Y))=
      chargedComponentFormula I Y H x y-chargedComponentFormula I Y H y x := by
  rw [← charged_tensor_image_square,actual_weighted_finite_tensor_read,
    charged_coefficient_scalar_identity,charged_coefficient_scalar_identity,
    actual_family_component_formula,actual_family_component_formula]

theorem actual_whole_fixed_law_reader_square (Y : ChargedSM.YukawaParameters I)
    (R : SU2) (hfix : wholeRetainedRight I R (ChargedSM.chargedOperation I Y)=
      ChargedSM.chargedOperation I Y) (H : HiggsProfile) (x y : OddIndex I → ℂ) :
    chargedComponentFormula I Y (profileRight R⁻¹ H) (oddRight I R⁻¹ x) (oddRight I R⁻¹ y)-
        chargedComponentFormula I Y (profileRight R⁻¹ H) (oddRight I R⁻¹ y) (oddRight I R⁻¹ x)=
      chargedComponentFormula I Y H x y-chargedComponentFormula I Y H y x := by
  have h := congrArg (weightedTensorRead H x y)
    ((actual_whole_retained_right_square I R (ChargedSM.chargedOperation I Y)).symm.trans
      (congrArg (chargedTensorEquiv I) hfix))
  dsimp only [wholeTensorRight,oddRightFree] at h
  rw [actual_whole_tensor_read_covariance] at h
  simpa only [actual_charged_weighted_read] using h

theorem actual_reversed_cross_reader_zero (Y : ChargedSM.YukawaParameters I)
    (H : HiggsProfile) (R : SU2) (l : ChargedSM.LeftOdd I) (r : ChargedSM.RightOdd I) :
    chargedComponentFormula I Y H
      (oddRight I R (Pi.single (.inr r) 1)) (oddRight I R (Pi.single (.inl l) 1))=0 := by
  classical
  simp [chargedComponentFormula,oddRight]

theorem actual_MIN_whole_polynomial_invariance_iff (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,wholeRetainedRight I R (ChargedSM.chargedOperation I Y)=
      ChargedSM.chargedOperation I Y) ↔ Y.up=Y.down ∧ Y.chargedLepton=0 := by
  classical
  constructor
  · intro h
    constructor
    · funext i j
      have e := actual_whole_fixed_law_reader_square I Y swapRight⁻¹ (h _)
        (realProfile (0,1)) (upLeftTest I i) (upRightTest I j)
      simp only [inv_inv] at e
      rw [actual_swapped_up_scalar_reader,actual_up_scalar_reader] at e
      have hz := actual_reversed_cross_reader_zero I Y (realProfile (0,1)) 1
        ((.inl (i,0,0,0)),false) ((.inl (j,0,1)),false)
      have hzR := actual_reversed_cross_reader_zero I Y
        (profileRight swapRight (realProfile (0,1))) swapRight
        ((.inl (i,0,0,0)),false) ((.inl (j,0,1)),false)
      have hzero : chargedComponentFormula I Y (realProfile (0,1))
          (upRightTest I j) (upLeftTest I i)=0 := by
        simpa [upLeftTest,upRightTest,oddRight_one] using hz
      have hzeroR : chargedComponentFormula I Y (profileRight swapRight (realProfile (0,1)))
          (oddRight I swapRight (upRightTest I j)) (oddRight I swapRight (upLeftTest I i))=0 := by
        simpa [upLeftTest,upRightTest] using hzR
      rw [hzero,hzeroR,sub_zero,sub_zero] at e
      exact e.symm
    · funext i j
      have e := actual_whole_fixed_law_reader_square I Y swapRight⁻¹ (h _)
        (realProfile (1,0)) (leptonLeftTest I i) (leptonRightTest I j)
      simp only [inv_inv] at e
      rw [actual_swapped_lepton_scalar_reader,actual_lepton_scalar_reader] at e
      have hz := actual_reversed_cross_reader_zero I Y (realProfile (1,0)) 1
        ((.inr (i,0,0)),false) ((.inr (.inr (j,1))),false)
      have hzR := actual_reversed_cross_reader_zero I Y
        (profileRight swapRight (realProfile (1,0))) swapRight
        ((.inr (i,0,0)),false) ((.inr (.inr (j,1))),false)
      have hzero : chargedComponentFormula I Y (realProfile (1,0))
          (leptonRightTest I j) (leptonLeftTest I i)=0 := by
        simpa [leptonLeftTest,leptonRightTest,oddRight_one] using hz
      have hzeroR : chargedComponentFormula I Y (profileRight swapRight (realProfile (1,0)))
          (oddRight I swapRight (leptonRightTest I j)) (oddRight I swapRight (leptonLeftTest I i))=0 := by
        simpa [leptonLeftTest,leptonRightTest] using hzR
      rw [hzero,hzeroR,sub_zero,sub_zero] at e
      exact e.symm
  · rintro ⟨ha,he⟩ R
    exact actual_received_MIN_polynomial_branch I Y ha he R

end AASCKleinGordon.StructuralSM.CustodialMatter
