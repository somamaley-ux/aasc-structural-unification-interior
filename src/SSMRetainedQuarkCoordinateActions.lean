import SSMRetainedQuarkFactorCommutant
import SSMGradedGaugeComponents
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The tensor-coordinate formulas refer to the actual retained quark
representation. No coordinate gauge action is assumed as a bridge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open Matrix ActualGauge InvariantTrilinears GradedGauge
open scoped TensorProduct Kronecker

theorem actual_quark_color_coordinates
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) (x : ActualGauge.Quark) :
    quarkCoordinates (smQuark (U,1,1) x) =
      (U.val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec (quarkCoordinates x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w =>
    ext ⟨i,a⟩
    simp [smQuark,MonoidHom.comp_apply,ambientInclusion,quark_pure_tensor,
      quark_coordinates_pure,actual_color_matrix_action,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
      mul_ite,Finset.sum_mul,mul_assoc]
  | add x y hx hy =>
    simp only [map_add,Matrix.mulVec_add,hx,hy]

theorem actual_quark_weak_coordinates
    (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : ActualGauge.Quark) :
    quarkCoordinates (smQuark (1,U,1) x) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ U.val).mulVec (quarkCoordinates x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w =>
    ext ⟨i,a⟩
    simp [smQuark,MonoidHom.comp_apply,ambientInclusion,quark_pure_tensor,
      quark_coordinates_pure,actual_weak_matrix_action,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
      ite_mul,mul_add,mul_left_comm]
  | add x y hx hy =>
    simp only [map_add,Matrix.mulVec_add,hx,hy]

def quarkCoordinateOperator (T : ActualGauge.Quark →ₗ[ℂ] ActualGauge.Quark) :
    (Fin 3 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 × Fin 2 → ℂ) :=
  quarkCoordinates.toLinearMap.comp (T.comp quarkCoordinates.symm.toLinearMap)

theorem actual_quark_intertwiner_scalar
    (T : ActualGauge.Quark →ₗ[ℂ] ActualGauge.Quark)
    (commutes : ∀ g : SMGroup, ∀ x : ActualGauge.Quark,
      T (smQuark g x) = smQuark g (T x)) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  let L := quarkCoordinateOperator T
  let M := LinearMap.toMatrix' L
  have restrict (g : SMGroup) (A : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
      (coordinates : ∀ x,quarkCoordinates (smQuark g x) = A.mulVec (quarkCoordinates x)) :
      A * M = M * A := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    change (Matrix.toLin' A).comp (Matrix.toLin' (LinearMap.toMatrix' L)) =
      (Matrix.toLin' (LinearMap.toMatrix' L)).comp (Matrix.toLin' A)
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    have equation := congrArg quarkCoordinates (commutes g (quarkCoordinates.symm v))
    simp only [coordinates] at equation
    have inverse_square : smQuark g (quarkCoordinates.symm v) =
        quarkCoordinates.symm (A.mulVec v) := by
      apply quarkCoordinates.injective
      rw [coordinates,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rw [inverse_square] at equation
    simpa only [L,quarkCoordinateOperator,LinearMap.comp_apply,LinearEquiv.coe_coe,
      Matrix.toLin'_apply] using equation.symm
  obtain ⟨c,scalar⟩ := actual_quark_factor_commutant_scalar M
    (fun U => restrict (U,1,1) _ (actual_quark_color_coordinates U))
    (fun U => restrict (1,U,1) _ (actual_quark_weak_coordinates U))
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro x
  apply quarkCoordinates.injective
  have eqn := congrArg (fun A => Matrix.toLin' A (quarkCoordinates x)) scalar
  simpa [M,L,quarkCoordinateOperator] using eqn

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
