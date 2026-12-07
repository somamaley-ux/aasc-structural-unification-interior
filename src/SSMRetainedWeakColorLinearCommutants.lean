import SSMRetainedGaugeFactorCommutant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Concrete linear commutants and their actual duals. Finite-dimensional
duality transfers an arbitrary dual intertwiner; no matrix or block form
of that intertwiner is presumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
open ActualGauge InvariantTrilinears

theorem actual_weak_linear_commutant_scalar
    (T : Doublet →ₗ[ℂ] Doublet)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ x : Doublet,
      T (U.val.mulVec x) = U.val.mulVec (T x)) :
    ∃ c : ℂ,T = c • LinearMap.id := by
  let M := LinearMap.toMatrix' T
  have matrix_commutes (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      U.val * M = M * U.val := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    change (Matrix.toLin' U.val).comp (Matrix.toLin' (LinearMap.toMatrix' T)) =
      (Matrix.toLin' (LinearMap.toMatrix' T)).comp (Matrix.toLin' U.val)
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact (commutes U x).symm
  obtain ⟨c,scalar⟩ := actual_weak_factor_commutant_scalar M matrix_commutes
  refine ⟨c,?_⟩
  have equation := congrArg (fun A => Matrix.toLin' A) scalar
  simpa [M] using equation

theorem actual_color_linear_commutant_scalar
    (T : Color →ₗ[ℂ] Color)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ x : Color,
      T (U.val.mulVec x) = U.val.mulVec (T x)) :
    ∃ c : ℂ,T = c • LinearMap.id := by
  let M := LinearMap.toMatrix' T
  have matrix_commutes (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
      U.val * M = M * U.val := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    change (Matrix.toLin' U.val).comp (Matrix.toLin' (LinearMap.toMatrix' T)) =
      (Matrix.toLin' (LinearMap.toMatrix' T)).comp (Matrix.toLin' U.val)
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact (commutes U x).symm
  obtain ⟨c,scalar⟩ := actual_color_factor_commutant_scalar M matrix_commutes
  refine ⟨c,?_⟩
  have equation := congrArg (fun A => Matrix.toLin' A) scalar
  simpa [M] using equation

def dualColorTranspose (T : ColorDual →ₗ[ℂ] ColorDual) : Color →ₗ[ℂ] Color :=
  (Module.evalEquiv ℂ Color).symm.toLinearMap.comp
    (T.dualMap.comp (Module.evalEquiv ℂ Color).toLinearMap)

theorem actual_dual_color_transpose_evaluation
    (T : ColorDual →ₗ[ℂ] ColorDual) (f : ColorDual) (x : Color) :
    f (dualColorTranspose T x) = T f x := by
  simp [dualColorTranspose,LinearMap.dualMap_apply,Module.Dual.eval_apply]

theorem actual_dual_color_linear_commutant_scalar
    (T : ColorDual →ₗ[ℂ] ColorDual)
    (commutes : ∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f : ColorDual,
      T (contragredient (specialLinearAction 3 U) f) =
        contragredient (specialLinearAction 3 U) (T f)) :
    ∃ c : ℂ,T = c • LinearMap.id := by
  have primal_commutes (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) (x : Color) :
      dualColorTranspose T (U.val.mulVec x) = U.val.mulVec (dualColorTranspose T x) := by
    apply (Module.evalEquiv ℂ Color).injective
    apply LinearMap.ext
    intro f
    change f (dualColorTranspose T (U.val.mulVec x)) =
      f (U.val.mulVec (dualColorTranspose T x))
    rw [actual_dual_color_transpose_evaluation]
    have equation := congrArg (fun L : ColorDual => L x) (commutes U⁻¹ f)
    have inverse : (specialLinearAction 3 U⁻¹).symm = specialLinearAction 3 U := by
      rw [map_inv]
      rfl
    simp only [contragredient_apply,inverse] at equation
    rw [← actual_color_matrix_action]
    rw [← actual_dual_color_transpose_evaluation] at equation
    simpa only [contragredient_apply,inverse,actual_color_matrix_action] using equation.symm
  obtain ⟨c,scalar⟩ := actual_color_linear_commutant_scalar (dualColorTranspose T) primal_commutes
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  rw [← actual_dual_color_transpose_evaluation,scalar]
  simp

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant
