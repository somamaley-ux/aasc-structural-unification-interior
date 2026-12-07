import SSMGradedGaugeScalarProgram
import SSMGradedGaugeChargedTensor

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u
variable (I : Type u) [Fintype I]

theorem finsupp_ite_evaluation {E : Type*} (P : Prop) [Decidable P]
    (f g : E →₀ ℂ) (e : E) :
    (if P then f else g) e=if P then f e else g e := by
  by_cases h : P <;> simp [h]

set_option maxHeartbeats 1600000 in
theorem component_scalar_tensor_basis (Y : ChargedSM.YukawaParameters I)
    (e : ChargedSM.EvenIndex) (o p : OddIndex I) :
    componentScalarTensor I Y (Finsupp.single e 1) (Finsupp.single o 1) (Finsupp.single p 1)=
      chargedCoefficientTensor I Y (e,o,p) := by
  classical
  rw [component_scalar_tensor_evaluation]
  rcases e with (a0|a0)
  all_goals rcases o with (⟨(⟨i,c,a,s⟩|⟨i,a,s⟩),b⟩|
    ⟨(⟨i,c,s⟩|(⟨i,c,s⟩|⟨i,s⟩)),b⟩)
  all_goals rcases p with (⟨(⟨j,d,w,t⟩|⟨j,w,t⟩),k⟩|
    ⟨(⟨j,d,t⟩|(⟨j,d,t⟩|⟨j,t⟩)),k⟩)
  all_goals cases b <;> cases k
  all_goals simp [chargedComponentFormula,chargedCoefficientTensor,
    chargedCoefficientVector,crossCoefficientTensor,Finsupp.single_apply,Finsupp.add_apply,Finsupp.zero_apply,Prod.mk.injEq,
    finsupp_ite_evaluation,ite_and,ChargedSM.epsilon]
  all_goals try (by_cases hc : c=d)
  all_goals fin_cases a0 <;> fin_cases a <;> fin_cases s <;> fin_cases t
  all_goals simp_all

theorem component_scalar_tensor_coefficient_evaluation (Y : ChargedSM.YukawaParameters I)
    (H : ChargedSM.EvenIndex →₀ ℂ) (x y : OddIndex I →₀ ℂ) :
    componentScalarTensor I Y H x y=
      coefficientEvaluation (chargedCoefficientTensor I Y) H x y := by
  rw [finite_trilinear_expansion]
  simp only [component_scalar_tensor_basis,smul_eq_mul,coefficientEvaluation]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem charged_coefficient_scalar_identity (Y : ChargedSM.YukawaParameters I)
    (H : ChargedSM.EvenIndex → ℂ) (x y : OddIndex I → ℂ) :
    coefficientEvaluation (chargedCoefficientTensor I Y) H x y=
      coordinateFamilyContraction I Y H x y := by
  let H0 := (Finsupp.linearEquivFunOnFinite ℂ ℂ ChargedSM.EvenIndex).symm H
  let x0 := (Finsupp.linearEquivFunOnFinite ℂ ℂ (OddIndex I)).symm x
  let y0 := (Finsupp.linearEquivFunOnFinite ℂ ℂ (OddIndex I)).symm y
  calc
    coefficientEvaluation (chargedCoefficientTensor I Y) H x y=componentScalarTensor I Y H0 x0 y0 :=
      (component_scalar_tensor_coefficient_evaluation I Y H0 x0 y0).symm
    _=chargedComponentFormula I Y H x y := component_scalar_tensor_evaluation I Y H0 x0 y0
    _=coordinateFamilyContraction I Y H x y := (actual_family_component_formula I Y H x y).symm

attribute [local irreducible] physicalEvenRepresentation physicalOddRepresentation

theorem actual_charged_tensor_invariant (Y : ChargedSM.YukawaParameters I)
    (g : ActualGauge.SMGroup) :
    actualGradedAction I g (chargedTensorEquiv I (ChargedSM.chargedOperation I Y))=
      chargedTensorEquiv I (ChargedSM.chargedOperation I Y) := by
  have h := graded_tensor_invariant physicalEvenRepresentation (physicalOddRepresentation I) g
    (chargedCoefficientTensor I Y) (fun H x y => by
      rw [charged_coefficient_scalar_identity,charged_coefficient_scalar_identity]
      exact coordinate_family_contraction_invariant I Y g⁻¹ H x y)
  calc
    actualGradedAction I g (chargedTensorEquiv I (ChargedSM.chargedOperation I Y))=
        actualGradedAction I g (finiteTensorImage gradedMonomialTrilinear (chargedCoefficientTensor I Y)) :=
      congrArg (actualGradedAction I g) (charged_tensor_image_square I Y).symm
    _=finiteTensorImage gradedMonomialTrilinear (chargedCoefficientTensor I Y) := h
    _=chargedTensorEquiv I (ChargedSM.chargedOperation I Y) := charged_tensor_image_square I Y

theorem actual_retained_charged_polynomial_invariant (Y : ChargedSM.YukawaParameters I)
    (g : ActualGauge.SMGroup) :
    actualRetainedLawAction I g (ChargedSM.chargedOperation I Y)=ChargedSM.chargedOperation I Y := by
  apply (chargedTensorEquiv I).injective
  exact (actual_retained_law_action_square I g (ChargedSM.chargedOperation I Y)).trans
    (actual_charged_tensor_invariant I Y g)

end AASCKleinGordon.StructuralSM.GradedGauge
