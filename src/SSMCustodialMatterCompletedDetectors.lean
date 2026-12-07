import SSMCustodialMatterPolynomialDetectors

/-! The independent conjugate slots make the actual h.c. completion
observable by a computed nilpotent coefficient detector. No physical probe
or quantum-state authority is asserted for this algebraic proof device. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.CustodialMatter
open GradedGauge ChargedPolynomial CustodialScalar
open scoped TensorProduct
universe u
variable (I : Type u) [Fintype I]
local instance : DecidableEq I := Classical.decEq _
attribute [local irreducible] chargedComponentFormula profileRight oddRight
attribute [local irreducible] ChargedSM.coefficient ChargedSM.chargedOperation
  chargedTensorEquiv actualTensorHc wholeRetainedRight weightedTensorRead
  polynomialHc exteriorHc

def FalseProfile (x : OddIndex I → ℂ) : Prop :=
  (∀ l : ChargedSM.LeftComponent I,x (.inl (l,true))=0) ∧
  (∀ r : ChargedSM.RightComponent I,x (.inr (r,true))=0)

omit [Fintype I] in
theorem actual_false_profile_preserved (R : SU2) (x : OddIndex I → ℂ)
    (hx : FalseProfile I x) : FalseProfile I (oddRight I R x) := by
  constructor
  · intro l
    simpa only [oddRight] using hx.1 l
  · intro r
    rcases r with r | (r | e)
    · simp [oddRight,hx.2]
    · simp [oddRight,hx.2]
    · simpa only [oddRight] using hx.2 (.inr (.inr e))

theorem actual_hc_charged_weighted_read_zero (Y : ChargedSM.YukawaParameters I)
    (H : HiggsProfile) (x y : OddIndex I → ℂ)
    (hx : FalseProfile I x) (hy : FalseProfile I y) :
    weightedTensorRead H x y
      (actualTensorHc I (chargedTensorEquiv I (ChargedSM.chargedOperation I Y)))=0 := by
  classical
  rw [charged_operation_tensor_square]
  simp_rw [map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨l,b⟩ _
  apply Finset.sum_eq_zero
  rintro ⟨r,c⟩ _
  cases b <;> cases c
  · rw [actualTensorHc,tensor_hc_tmul]
    rw [exterior_hc_mul,exterior_hc_odd,exterior_hc_odd,actual_weighted_tensor_read,map_mul,
      actual_weighted_generator,actual_weighted_generator]
    simp [oddConjugateIndex,hx.1,hx.2,hy.1,hy.2,creation]
  · cases l <;> rcases r with r | r <;>
      simp [ChargedSM.coefficient,actualTensorHc]
  · cases l <;> rcases r with r | r <;>
      simp [ChargedSM.coefficient,actualTensorHc]
  · cases l <;> rcases r with r | r <;>
      simp [ChargedSM.coefficient,actualTensorHc]

theorem actual_completed_fixed_law_reader_square (Y : ChargedSM.YukawaParameters I)
    (R : SU2)
    (hfix : wholeRetainedRight I R
        (ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y))=
      ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y))
    (H : HiggsProfile) (x y : OddIndex I → ℂ)
    (hx : FalseProfile I x) (hy : FalseProfile I y) :
    chargedComponentFormula I Y (profileRight R⁻¹ H) (oddRight I R⁻¹ x) (oddRight I R⁻¹ y)-
        chargedComponentFormula I Y (profileRight R⁻¹ H) (oddRight I R⁻¹ y) (oddRight I R⁻¹ x)=
      chargedComponentFormula I Y H x y-chargedComponentFormula I Y H y x := by
  have h := congrArg (weightedTensorRead H x y)
    ((actual_whole_retained_right_square I R
      (ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y))).symm.trans
        (congrArg (chargedTensorEquiv I) hfix))
  dsimp only [wholeTensorRight,oddRightFree] at h
  rw [actual_whole_tensor_read_covariance] at h
  have hsplit : chargedTensorEquiv I
      (ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y))=
      chargedTensorEquiv I (ChargedSM.chargedOperation I Y)+
        actualTensorHc I (chargedTensorEquiv I (ChargedSM.chargedOperation I Y)) := by
    exact ((chargedTensorEquiv I).map_add' _ _).trans
      (congrArg (fun z => chargedTensorEquiv I (ChargedSM.chargedOperation I Y)+z)
        (actual_retained_hc_square I (ChargedSM.chargedOperation I Y)))
  have hreadadd (H' : HiggsProfile) (x' y' : OddIndex I → ℂ)
      (z w : ChargedTensorAlgebra I) :
      weightedTensorRead H' x' y' (z+w)=weightedTensorRead H' x' y' z+
        weightedTensorRead H' x' y' w := (weightedTensorRead H' x' y').map_add' z w
  simp only [hsplit,hreadadd] at h
  have heval (H' : HiggsProfile) : evenRightProfileHom R⁻¹ H'=profileRight R⁻¹ H' := rfl
  have hodd (z : OddIndex I → ℂ) : oddRightHom I R⁻¹ z=oddRight I R⁻¹ z := rfl
  simp only [heval,hodd] at h
  rw [actual_hc_charged_weighted_read_zero I Y _ _ _
        (actual_false_profile_preserved I R⁻¹ x hx) (actual_false_profile_preserved I R⁻¹ y hy),
    actual_hc_charged_weighted_read_zero I Y H x y hx hy,add_zero,add_zero,
    actual_charged_weighted_read,actual_charged_weighted_read] at h
  exact h

omit [Fintype I] in
theorem actual_left_basis_false (l : ChargedSM.LeftComponent I) :
    FalseProfile I (Pi.single (.inl (l,false)) (1:ℂ)) := by
  classical
  constructor <;> intro k <;> simp

omit [Fintype I] in
theorem actual_right_basis_false (r : ChargedSM.RightComponent I) :
    FalseProfile I (Pi.single (.inr (r,false)) (1:ℂ)) := by
  classical
  constructor <;> intro k <;> simp

theorem actual_MIN_completed_polynomial_invariance_iff (Y : ChargedSM.YukawaParameters I) :
    (∀ R : SU2,wholeRetainedRight I R
      (ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y))=
        ChargedSM.chargedOperation I Y+actualRetainedHc I (ChargedSM.chargedOperation I Y)) ↔ Y.up=Y.down ∧ Y.chargedLepton=0 := by
  classical
  constructor
  · intro h
    constructor
    · funext i j
      have e := actual_completed_fixed_law_reader_square I Y swapRight⁻¹ (h _)
        (realProfile (0,1)) (upLeftTest I i) (upRightTest I j)
        (actual_left_basis_false I (.inl (i,0,0,0)))
        (actual_right_basis_false I (.inl (j,0,1)))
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
      have e := actual_completed_fixed_law_reader_square I Y swapRight⁻¹ (h _)
        (realProfile (1,0)) (leptonLeftTest I i) (leptonRightTest I j)
        (actual_left_basis_false I (.inr (i,0,0)))
        (actual_right_basis_false I (.inr (.inr (j,1))))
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
    have hY : Y=alignedMinimalYukawa I Y.up := by
      cases Y
      cases ha
      cases he
      rfl
    rw [hY]
    exact actual_aligned_original_plus_hc_invariant I _ R


end AASCKleinGordon.StructuralSM.CustodialMatter
