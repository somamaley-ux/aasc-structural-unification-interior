import SSMGradedGaugeRealLaw

/-! An actual exterior-algebra projection recovers the holomorphic branch
from its real completion. Thus adding h.c. does not erase complex source
coefficients or identify independent original/conjugate generators. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u)

def originalOddFlag : OddIndex I → Bool
  | .inl (_,b) => !b
  | .inr (_,b) => !b

def originalOddProjectionLinear : (OddIndex I →₀ ChargedSM.EvenPolynomial) →ₗ[ChargedSM.EvenPolynomial]
    (OddIndex I →₀ ChargedSM.EvenPolynomial) :=
  Finsupp.linearCombination ChargedSM.EvenPolynomial
    (fun k => if originalOddFlag I k then Finsupp.single k 1 else 0)

def originalOddProjection : ChargedSM.LawAlgebra I →ₐ[ChargedSM.EvenPolynomial]
    ChargedSM.LawAlgebra I := ExteriorAlgebra.map (originalOddProjectionLinear I)

theorem original_odd_projection_generator (k : OddIndex I) :
    originalOddProjection I (ChargedPolynomial.odd ChargedSM.EvenPolynomial k)=
      if originalOddFlag I k then ChargedPolynomial.odd ChargedSM.EvenPolynomial k else 0 := by
  classical
  simp only [originalOddProjection,ChargedPolynomial.odd,ExteriorAlgebra.map_apply_ι,
    originalOddProjectionLinear,Finsupp.linearCombination_single,one_smul]
  split <;> simp_all

theorem charged_coefficient_true_left (Y : ChargedSM.YukawaParameters I)
    (l : ChargedSM.LeftComponent I) (r : ChargedSM.RightOdd I) :
    ChargedSM.coefficient I Y (l,true) r=0 := by
  cases l <;> rcases r with ⟨r,b⟩ <;> cases b <;> rfl

theorem charged_coefficient_true_right (Y : ChargedSM.YukawaParameters I)
    (l : ChargedSM.LeftOdd I) (r : ChargedSM.RightComponent I) :
    ChargedSM.coefficient I Y l (r,true)=0 := by
  rcases l with ⟨l,b⟩
  rcases r with (r|r)
  · cases b <;> cases l <;> rfl
  · cases r <;> cases b <;> cases l <;> rfl

variable [Fintype I]

theorem original_projection_charged (Y : ChargedSM.YukawaParameters I) :
    originalOddProjection I (ChargedSM.chargedOperation I Y)=ChargedSM.chargedOperation I Y := by
  classical
  unfold ChargedSM.chargedOperation ChargedPolynomial.chargedSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rcases l with ⟨l,b⟩
  rcases r with ⟨r,c⟩
  cases b <;> cases c <;>
    simp [map_smul,map_mul,original_odd_projection_generator,originalOddFlag,
      charged_coefficient_true_left,charged_coefficient_true_right]

theorem original_projection_hc_charged (Y : ChargedSM.YukawaParameters I) :
    originalOddProjection I (actualRetainedHc I (ChargedSM.chargedOperation I Y))=0 := by
  classical
  unfold ChargedSM.chargedOperation ChargedPolynomial.chargedSum
  rw [actual_retained_hc_sum,map_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [actual_retained_hc_sum,map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rcases l with ⟨l,b⟩
  rcases r with ⟨r,c⟩
  cases b <;> cases c <;>
    simp [actual_retained_hc_coefficient_smul,actual_retained_hc_mul,
      actual_retained_hc_odd,map_smul,map_mul,original_odd_projection_generator,
      originalOddFlag,oddConjugateIndex,charged_coefficient_true_left,
      charged_coefficient_true_right]

theorem real_charged_original_retraction (Y : ChargedSM.YukawaParameters I) :
    originalOddProjection I (realChargedOperation I Y)=ChargedSM.chargedOperation I Y := by
  rw [realChargedOperation,realLawCompletion,map_add,original_projection_charged,
    original_projection_hc_charged,add_zero]

theorem real_charged_ne_zero (Y : ChargedSM.YukawaParameters I)
    (hY : ChargedSM.chargedOperation I Y≠0) : realChargedOperation I Y≠0 := by
  intro hz
  apply hY
  rw [← real_charged_original_retraction I Y,hz,map_zero]

theorem real_charged_complex_parameters_injective : Function.Injective (realChargedOperation I) := by
  intro Y Z h
  apply ChargedSM.actual_charged_tensor_reconstruction I
  have hh := congrArg (originalOddProjection I) h
  rwa [real_charged_original_retraction,real_charged_original_retraction] at hh

omit [Fintype I] in
theorem original_projection_complex_smul (c : ℂ) (x : ChargedSM.LawAlgebra I) :
    originalOddProjection I (c • x)=c • originalOddProjection I x :=
  map_smul ((originalOddProjection I).restrictScalars ℂ) c x

omit [Fintype I] in
theorem actual_retained_hc_sub (x y : ChargedSM.LawAlgebra I) :
    actualRetainedHc I (x-y)=actualRetainedHc I x-actualRetainedHc I y :=
  (actualRetainedHcSemilinear I).map_sub x y

omit [Fintype I] in
theorem original_projection_lh (i : I) (s : Fin 2) :
    originalOddProjection I (lhOriginalElement I i s)=lhOriginalElement I i s := by
  rw [lh_original_literal,map_sub,map_smul,map_smul]
  simp only [original_odd_projection_generator,originalLeptonIndex,originalOddFlag,
    Bool.not_false,reduceIte]

omit [Fintype I] in
theorem original_projection_hc_lh (i : I) (s : Fin 2) :
    originalOddProjection I (actualRetainedHc I (lhOriginalElement I i s))=0 := by
  rw [lh_original_literal,actual_retained_hc_sub,actual_retained_hc_coefficient_smul,
    actual_retained_hc_coefficient_smul,actual_retained_hc_odd,actual_retained_hc_odd,
    map_sub,map_smul,map_smul]
  simp only [original_odd_projection_generator,originalLeptonIndex,oddConjugateIndex,
    originalOddFlag,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,smul_zero,sub_self]

theorem original_projection_neutral (κ : I → I → ℂ) :
    originalOddProjection I (neutralWeinbergOperation I κ)=neutralWeinbergOperation I κ := by
  simp only [neutralWeinbergOperation,original_projection_complex_smul,map_sum,
    neutralOriginalPair,map_sub,map_mul,original_projection_lh]

omit [Fintype I] in
theorem original_projection_hc_neutral_pair (i j : I) :
    originalOddProjection I (actualRetainedHc I (neutralOriginalPair I i j))=0 := by
  rw [neutralOriginalPair,actual_retained_hc_sub,actual_retained_hc_mul,actual_retained_hc_mul,
    map_sub,map_mul,map_mul,original_projection_hc_lh,original_projection_hc_lh,
    original_projection_hc_lh,original_projection_hc_lh]
  simp

theorem original_projection_hc_neutral (κ : I → I → ℂ) :
    originalOddProjection I (actualRetainedHc I (neutralWeinbergOperation I κ))=0 := by
  unfold neutralWeinbergOperation
  rw [actual_retained_hc_smul,original_projection_complex_smul]
  suffices originalOddProjection I
      (actualRetainedHc I (∑ i : I,∑ j : I,κ i j • neutralOriginalPair I i j))=0 by
    rw [this,smul_zero]
  rw [actual_retained_hc_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [actual_retained_hc_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [actual_retained_hc_smul,original_projection_complex_smul,
    original_projection_hc_neutral_pair,smul_zero]

theorem real_neutral_original_retraction (κ : I → I → ℂ) :
    originalOddProjection I (realNeutralWeinbergOperation I κ)=neutralWeinbergOperation I κ := by
  rw [realNeutralWeinbergOperation,realLawCompletion,map_add,original_projection_neutral,
    original_projection_hc_neutral,add_zero]

theorem generated_real_neutral_ne_zero [DecidableEq I] [Nonempty I]
    (μ v : ℝ) (hμ : μ≠0) (hv : v≠0) :
    realNeutralWeinbergOperation I (GenerationPacket.neutralWeinbergTensor μ v)≠0 := by
  intro hz
  apply generated_neutral_field_polynomial_ne_zero I μ v hμ hv
  change neutralWeinbergOperation I (GenerationPacket.neutralWeinbergTensor μ v)=0
  rw [← real_neutral_original_retraction I _,hz,map_zero]

end AASCKleinGordon.StructuralSM.GradedGauge
