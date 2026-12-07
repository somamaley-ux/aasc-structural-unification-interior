import SSMRetainedActualGaugeCoordinateMatrices
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Group laws for the actual finite chiral coordinate matrices, derived from
the original representation on each tensor/dual carrier. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

def actualGaugeCoordinateEquiv (f : ChiralSpecies) (g : SMGroup) :
    (ChiralGaugeIndex f → ℂ) ≃ₗ[ℂ] (ChiralGaugeIndex f → ℂ) :=
  ((chiralGaugeCoordinates f).symm.trans (chiralGaugeRepresentation f g)).trans
    (chiralGaugeCoordinates f)

theorem actual_coordinate_matrix_toMatrix (f : ChiralSpecies) (g : SMGroup) :
    actualChiralCoordinateMatrix f g =
      LinearMap.toMatrix' (actualGaugeCoordinateEquiv f g).toLinearMap := rfl

theorem actual_coordinate_equiv_one (f : ChiralSpecies) :
    actualGaugeCoordinateEquiv f 1 = 1 := by
  ext x
  simp [actualGaugeCoordinateEquiv]

theorem actual_coordinate_equiv_mul (f : ChiralSpecies) (g h : SMGroup) :
    actualGaugeCoordinateEquiv f (g*h) =
      actualGaugeCoordinateEquiv f g * actualGaugeCoordinateEquiv f h := by
  ext x
  simp [actualGaugeCoordinateEquiv,map_mul,LinearEquiv.mul_apply]

theorem actual_coordinate_matrix_one (f : ChiralSpecies) :
    actualChiralCoordinateMatrix f 1 = 1 := by
  rw [actual_coordinate_matrix_toMatrix,actual_coordinate_equiv_one]
  exact LinearMap.toMatrix'_one

theorem actual_coordinate_matrix_mul (f : ChiralSpecies) (g h : SMGroup) :
    actualChiralCoordinateMatrix f (g*h) =
      actualChiralCoordinateMatrix f g * actualChiralCoordinateMatrix f h := by
  simp only [actual_coordinate_matrix_toMatrix,actual_coordinate_equiv_mul]
  exact LinearMap.toMatrix'_comp _ _

def actualCoordinateMatrixHom (f : ChiralSpecies) :
    SMGroup →* Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ where
  toFun := actualChiralCoordinateMatrix f
  map_one' := actual_coordinate_matrix_one f
  map_mul' := actual_coordinate_matrix_mul f

theorem actual_coordinate_matrix_inverse_left (f : ChiralSpecies) (g : SMGroup) :
    actualChiralCoordinateMatrix f g⁻¹ * actualChiralCoordinateMatrix f g = 1 := by
  rw [← actual_coordinate_matrix_mul,inv_mul_cancel,actual_coordinate_matrix_one]

theorem actual_coordinate_matrix_inverse_right (f : ChiralSpecies) (g : SMGroup) :
    actualChiralCoordinateMatrix f g * actualChiralCoordinateMatrix f g⁻¹ = 1 := by
  rw [← actual_coordinate_matrix_mul,mul_inv_cancel,actual_coordinate_matrix_one]

theorem actual_coordinate_matrix_action (f : ChiralSpecies) (g : SMGroup)
    (x : ChiralGaugeCarrier f) :
    (actualChiralCoordinateMatrix f g).mulVec (chiralGaugeCoordinates f x) =
      chiralGaugeCoordinates f (chiralGaugeRepresentation f g x) := by
  rw [actual_coordinate_matrix_toMatrix,LinearMap.toMatrix'_mulVec]
  simp [actualGaugeCoordinateEquiv]

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
