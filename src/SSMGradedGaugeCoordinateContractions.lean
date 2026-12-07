import SSMGradedGaugeComponents
import SSMGradedGaugeFullContractions

noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
open ActualGauge InvariantTrilinears
open scoped TensorProduct

@[simp] theorem quark_coordinate_basis (c : Fin 3) (a : Fin 2) :
    quarkCoordinates ((Pi.single c 1 : Color) ⊗ₜ[ℂ] (Pi.single a 1 : Doublet))=
      Pi.single (c,a) 1 := by
  ext p
  rcases p with ⟨d,b⟩
  by_cases hc : d=c <;> by_cases ha : b=a <;>
    simp [quark_coordinates_pure,Pi.single_apply,hc,ha,Prod.mk.injEq]

theorem quark_coordinate_reconstruction (Q : Quark) :
    Q=∑ c : Fin 3,∑ a : Fin 2,quarkCoordinates Q (c,a) •
      ((Pi.single c 1 : Color) ⊗ₜ[ℂ] (Pi.single a 1 : Doublet)) := by
  apply quarkCoordinates.injective
  simp only [map_sum,map_smul,quark_coordinate_basis]
  ext p
  rcases p with ⟨d,b⟩
  fin_cases b <;> simp [Pi.single_apply,Prod.mk.injEq]

theorem dual_coordinate_evaluation {K : Type*} [Fintype K] [DecidableEq K]
    (f : Module.Dual ℂ (K → ℂ)) (x : K → ℂ) :
    f x=∑ k : K,dualCoordinates K f k*x k := by
  have hx : x=∑ k : K,x k • (Pi.single k 1 : K → ℂ) := by
    ext k;simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum,map_smul,smul_eq_mul,dual_coordinates_apply,mul_comm]

theorem alternating_basis (a : Fin 2) (H : Doublet) :
    alternating (Pi.single a 1) H=∑ b : Fin 2,ChargedSM.epsilon a b*H b := by
  fin_cases a <;> norm_num [alternating,Pi.single_apply,ChargedSM.epsilon,Fin.sum_univ_succ]

theorem full_up_coordinate_formula (H : Doublet) (f : ColorDual) (Q : Quark) :
    fullUp H f Q=∑ c : Fin 3,∑ a : Fin 2,∑ b : Fin 2,
      quarkCoordinates Q (c,a)*dualCoordinates (Fin 3) f c*ChargedSM.epsilon a b*H b := by
  conv_lhs => rw [quark_coordinate_reconstruction Q]
  simp only [map_sum,map_smul,full_up_pure,smul_eq_mul,alternating_basis,
    ← dual_coordinates_apply,Finset.mul_sum,mul_assoc]

theorem full_down_coordinate_formula (H : WeakDual) (f : ColorDual) (Q : Quark) :
    fullDown H f Q=∑ c : Fin 3,∑ a : Fin 2,
      quarkCoordinates Q (c,a)*dualCoordinates (Fin 3) f c*dualCoordinates (Fin 2) H a := by
  conv_lhs => rw [quark_coordinate_reconstruction Q]
  simp only [map_sum,map_smul,full_down_pure,smul_eq_mul,← dual_coordinates_apply,mul_assoc]

end AASCKleinGordon.StructuralSM.GradedGauge
