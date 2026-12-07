import SSMGradedGaugeBilinearLift
import SSMGradedGaugePhysicalAction
import SSMGradedGaugeFullContractions

/-! The actual LH alternating tensor on the existing fields. Its full-profile
identity is proved from the actual SU(2) action and cancelling hypercharges. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge InvariantTrilinears
open scoped TensorProduct
universe u v w

section FiniteReadout
variable {E : Type u} {O : Type v} [Fintype E] [Fintype O]
variable {B : Type w} [AddCommGroup B] [Module ℂ B]

def bilinearImageLinear (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B) :
    (E × O → ℂ) →ₗ[ℂ] B where
  toFun := bilinearTensorImage T
  map_add' := by intros;simp [bilinearTensorImage,add_smul,Finset.sum_add_distrib]
  map_smul' := by intros;simp [bilinearTensorImage,Finset.smul_sum,smul_smul]

@[simp] theorem bilinear_image_linear_single [DecidableEq E] [DecidableEq O]
    (T : (E →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) →ₗ[ℂ] B) (p : E × O) (c : ℂ) :
    bilinearImageLinear T (Pi.single p c)=
      c • T (Finsupp.single p.1 1) (Finsupp.single p.2 1) := by
  classical
  simp [bilinearImageLinear,bilinearTensorImage,Pi.single_apply]

def bilinearReadoutLinear (x : E → ℂ) (y : O → ℂ) : (E × O → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun C => bilinearCoefficientEvaluation C x y
  map_add' := by intros;simp [bilinearCoefficientEvaluation,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c C
    simp only [bilinearCoefficientEvaluation,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro p _
    ring

@[simp] theorem bilinear_readout_linear_single [DecidableEq E] [DecidableEq O]
    (x : E → ℂ) (y : O → ℂ) (p : E × O) (c : ℂ) :
    bilinearReadoutLinear x y (Pi.single p c)=c*x p.1*y p.2 := by
  classical
  simp [bilinearReadoutLinear,bilinearCoefficientEvaluation,Pi.single_apply]

end FiniteReadout

theorem actual_lh_scalar_invariant (g : SMGroup) (L H : Doublet) :
    alternating (smLepton g L) (smHiggs g H)=alternating L H := by
  change alternating
    (charge (-3) (Unitary.toUnits g.2.2) • specialLinearAction 2 g.2.1 L)
    (charge 3 (Unitary.toUnits g.2.2) • specialLinearAction 2 g.2.1 H)=_
  rw [alternating_smul_left,alternating_smul_right,
    actual_weak_matrix_action,actual_weak_matrix_action,
    alternating_invariant g.2.1.val (weak_determinant_one g.2.1),← mul_assoc,
    ← charge_add]
  norm_num [charge]

variable (I : Type u) [Fintype I]

def originalLeptonIndex (i : I) (a s : Fin 2) : OddIndex I :=
  .inl (.inr (i,a,s),false)

def lhCoefficientTensor (i : I) (s : Fin 2) : ChargedSM.EvenIndex × OddIndex I → ℂ := by
  classical
  exact ∑ a : Fin 2,∑ b : Fin 2,
    Pi.single (.inl b,originalLeptonIndex I i a s) (ChargedSM.epsilon a b)

def lhScalarProfile (i : I) (s : Fin 2) (H : ChargedSM.EvenIndex → ℂ)
    (x : OddIndex I → ℂ) : ℂ :=
  alternating (fun a => x (originalLeptonIndex I i a s)) (fun b => H (.inl b))

theorem lh_coefficient_scalar_identity (i : I) (s : Fin 2)
    (H : ChargedSM.EvenIndex → ℂ) (x : OddIndex I → ℂ) :
    bilinearCoefficientEvaluation (lhCoefficientTensor I i s) H x=
      lhScalarProfile I i s H x := by
  classical
  change bilinearReadoutLinear H x (lhCoefficientTensor I i s)=_
  unfold lhCoefficientTensor
  simp only [map_sum,bilinear_readout_linear_single]
  simp [lhScalarProfile,Fin.sum_univ_succ,ChargedSM.epsilon,alternating]
  ring

omit [Fintype I] in
theorem lh_scalar_profile_invariant (i : I) (s : Fin 2) (g : SMGroup)
    (H : ChargedSM.EvenIndex → ℂ) (x : OddIndex I → ℂ) :
    lhScalarProfile I i s (physicalEvenRepresentation g H) (physicalOddRepresentation I g x)=
      lhScalarProfile I i s H x := by
  change alternating (smLepton g (fun a => x (originalLeptonIndex I i a s)))
    (smHiggs g (fun b => H (.inl b)))=_
  exact actual_lh_scalar_invariant g _ _

def lhTensorElement (i : I) (s : Fin 2) : ChargedTensorAlgebra I :=
  bilinearTensorImage gradedMonomialBilinear (lhCoefficientTensor I i s)

theorem actual_lh_tensor_invariant (i : I) (s : Fin 2) (g : SMGroup) :
    actualGradedAction I g (lhTensorElement I i s)=lhTensorElement I i s := by
  apply graded_bilinear_tensor_invariant physicalEvenRepresentation
    (physicalOddRepresentation I) g
  intro H x
  rw [lh_coefficient_scalar_identity,lh_coefficient_scalar_identity]
  exact lh_scalar_profile_invariant I i s g⁻¹ H x

theorem lh_tensor_literal (i : I) (s : Fin 2) :
    lhTensorElement I i s=
      ∑ a : Fin 2,∑ b : Fin 2,ChargedSM.epsilon a b •
        (MvPolynomial.X (.inl b) ⊗ₜ[ℂ]
          ChargedPolynomial.odd ℂ (originalLeptonIndex I i a s)) := by
  classical
  change bilinearImageLinear gradedMonomialBilinear (lhCoefficientTensor I i s)=_
  unfold lhCoefficientTensor
  simp only [map_sum,bilinear_image_linear_single]
  simp [gradedMonomialBilinear,polynomialLinear,ChargedPolynomial.odd]

end AASCKleinGordon.StructuralSM.GradedGauge
