import SSMRetainedActualGaugeMatrixGroup

/-! Canonical coordinate unitarity of the actual chiral tensor/dual action.
The adjoint equality is derived from the original SU and U(1) operations. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

theorem actual_special_unitary_inverse_entries {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.specialUnitaryGroup n ℂ) (i j : n) :
    (U⁻¹).val i j = star (U.val j i) := rfl

theorem actual_unitary_phase_inverse_value (z : unitary ℂ) :
    (z⁻¹:unitary ℂ).val = star (z:ℂ) := rfl

theorem actual_coordinate_matrix_inverse_adjoint (f : ChiralSpecies) (g : SMGroup) :
    actualChiralCoordinateMatrix f g⁻¹ = (actualChiralCoordinateMatrix f g)ᴴ := by
  simp_rw [actual_full_gauge_coordinate_matrix]
  cases f <;> ext i j <;>
    simp [explicitGaugeCoordinateMatrix,Matrix.conjTranspose_apply,
      actual_special_unitary_inverse_entries,actual_unitary_phase_inverse_value,
      StarMul.star_mul,mul_comm,mul_left_comm]

theorem actual_coordinate_matrix_star_mul (f : ChiralSpecies) (g : SMGroup) :
    (actualChiralCoordinateMatrix f g)ᴴ * actualChiralCoordinateMatrix f g = 1 := by
  rw [← actual_coordinate_matrix_inverse_adjoint]
  exact actual_coordinate_matrix_inverse_left f g

theorem actual_coordinate_matrix_mul_star (f : ChiralSpecies) (g : SMGroup) :
    actualChiralCoordinateMatrix f g * (actualChiralCoordinateMatrix f g)ᴴ = 1 := by
  rw [← actual_coordinate_matrix_inverse_adjoint]
  exact actual_coordinate_matrix_inverse_right f g

def actualUnitaryCoordinateMatrix (f : ChiralSpecies) (g : SMGroup) :
    unitary (Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ) :=
  ⟨actualChiralCoordinateMatrix f g,
    actual_coordinate_matrix_star_mul f g,actual_coordinate_matrix_mul_star f g⟩

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
