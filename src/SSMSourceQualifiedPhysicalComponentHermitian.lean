import SSMSourceQualifiedConjugateCoordinateDual
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Standard Hermitian preservation derived from the actual SU color/weak
matrices, their tensor product, unit phases and their coordinate duals.  No
polynomial covariance or invariant coefficient identity is received. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge

open Matrix ActualGauge InvariantTrilinears
open scoped BigOperators TensorProduct Kronecker
universe u

theorem standardHermitian_phase {K : Type u} [Fintype K]
    (z : unitary ℂ) (x y : K → ℂ) :
    standardHermitian ((z : ℂ) • x) ((z : ℂ) • y) = standardHermitian x y := by
  unfold standardHermitian
  apply Finset.sum_congr rfl
  intro k _
  change star ((z : ℂ) * x k) * ((z : ℂ) * y k) = _
  rw [StarMul.star_mul]
  calc
    _ =
        (star (z : ℂ) * (z : ℂ)) * (star (x k) * y k) := by ring
    _ = _ := by rw [z.prop.1, one_mul]

theorem standardHermitian_conjugate {K : Type u} [Fintype K] (x y : K → ℂ) :
    standardHermitian (fun k => star (x k)) (fun k => star (y k)) =
      star (standardHermitian x y) := by
  simp [standardHermitian, StarMul.star_mul, mul_comm]

theorem coordinate_dual_preserves_standardHermitian
    {G : Type*} [Group G] (K : Type u) [Fintype K]
    (ρ : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G)
    (preserves : ∀ x y, standardHermitian (ρ g x) (ρ g y) = standardHermitian x y)
    (x y : K → ℂ) :
    standardHermitian (coordinateDualRepresentation K ρ g x)
      (coordinateDualRepresentation K ρ g y) = standardHermitian x y := by
  have hx := coordinate_dual_of_actual_hermitian_preservation K ρ g preserves (fun k => star (x k))
  have hy := coordinate_dual_of_actual_hermitian_preservation K ρ g preserves (fun k => star (y k))
  simp only [star_star] at hx hy
  rw [hx, hy, standardHermitian_conjugate, preserves, standardHermitian_conjugate, star_star]

def colorCoordinateRepresentation : SMGroup →* ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :=
  (specialLinearAction 3).comp (MonoidHom.fst _ _)

theorem actual_color_preserves_standardHermitian (g : SMGroup) (x y : Fin 3 → ℂ) :
    standardHermitian (colorCoordinateRepresentation g x) (colorCoordinateRepresentation g y) =
      standardHermitian x y :=
  actual_unitary_preserves_standardHermitian (specialToUnitary 3 g.1) x y

theorem actual_weak_preserves_standardHermitian (g : SMGroup) (x y : Fin 2 → ℂ) :
    standardHermitian (specialLinearAction 2 g.2.1 x) (specialLinearAction 2 g.2.1 y) =
      standardHermitian x y :=
  actual_unitary_preserves_standardHermitian (specialToUnitary 2 g.2.1) x y

theorem actual_higgs_preserves_standardHermitian (g : SMGroup) (x y : Fin 2 → ℂ) :
    standardHermitian (componentHiggs g x) (componentHiggs g y) = standardHermitian x y := by
  change standardHermitian
    ((↑(Unitary.toUnits g.2.2 ^ (3 : ℤ)) : ℂ) • specialLinearAction 2 g.2.1 x)
    ((↑(Unitary.toUnits g.2.2 ^ (3 : ℤ)) : ℂ) • specialLinearAction 2 g.2.1 y) = _
  exact (standardHermitian_phase (g.2.2 ^ (3 : ℤ)) _ _).trans
    (actual_weak_preserves_standardHermitian g x y)

theorem actual_lepton_preserves_standardHermitian (g : SMGroup) (x y : Fin 2 → ℂ) :
    standardHermitian (componentLepton g x) (componentLepton g y) = standardHermitian x y := by
  change standardHermitian
    ((↑(Unitary.toUnits g.2.2 ^ (-3 : ℤ)) : ℂ) • specialLinearAction 2 g.2.1 x)
    ((↑(Unitary.toUnits g.2.2 ^ (-3 : ℤ)) : ℂ) • specialLinearAction 2 g.2.1 y) = _
  simpa only [Units.val_zpow_eq_zpow_val, Unitary.coe_zpow] using
    (standardHermitian_phase (g.2.2 ^ (-3 : ℤ)) _ _).trans
      (actual_weak_preserves_standardHermitian g x y)

theorem actual_up_is_weighted_coordinate_dual (g : SMGroup) (x : Fin 3 → ℂ) :
    componentUp g x = ((g.2.2 ^ (-4 : ℤ) : unitary ℂ) : ℂ) •
      coordinateDualRepresentation (Fin 3) colorCoordinateRepresentation g x := by
  simp [componentUp, smUp, upRepresentation, weighted, transportRepresentation,
    coordinateDualRepresentation, colorCoordinateRepresentation, contragredient,
    ambientInclusion, colorRepresentation, hyperchargeCharacter, scale,
    LinearEquiv.smulOfUnit, Units.smul_def]
  rw [Unitary.coe_inv, Unitary.coe_zpow]

theorem actual_down_is_weighted_coordinate_dual (g : SMGroup) (x : Fin 3 → ℂ) :
    componentDown g x = ((g.2.2 ^ (2 : ℤ) : unitary ℂ) : ℂ) •
      coordinateDualRepresentation (Fin 3) colorCoordinateRepresentation g x := by
  simp [componentDown, smDown, downRepresentation, weighted, transportRepresentation,
    coordinateDualRepresentation, colorCoordinateRepresentation, contragredient,
    ambientInclusion, colorRepresentation, hyperchargeCharacter, scale,
    LinearEquiv.smulOfUnit, Units.smul_def]
  rw [Unitary.coe_zpow]

theorem actual_up_preserves_standardHermitian (g : SMGroup) (x y : Fin 3 → ℂ) :
    standardHermitian (componentUp g x) (componentUp g y) = standardHermitian x y := by
  rw [actual_up_is_weighted_coordinate_dual, actual_up_is_weighted_coordinate_dual]
  exact (standardHermitian_phase (g.2.2 ^ (-4 : ℤ)) _ _).trans
    (coordinate_dual_preserves_standardHermitian (Fin 3) colorCoordinateRepresentation g
      (actual_color_preserves_standardHermitian g) x y)

theorem actual_down_preserves_standardHermitian (g : SMGroup) (x y : Fin 3 → ℂ) :
    standardHermitian (componentDown g x) (componentDown g y) = standardHermitian x y := by
  rw [actual_down_is_weighted_coordinate_dual, actual_down_is_weighted_coordinate_dual]
  exact (standardHermitian_phase (g.2.2 ^ (2 : ℤ)) _ _).trans
    (coordinate_dual_preserves_standardHermitian (Fin 3) colorCoordinateRepresentation g
      (actual_color_preserves_standardHermitian g) x y)

theorem actual_charged_preserves_scalarHermitian (g : SMGroup) (x y : ℂ) :
    star (componentCharged g x) * componentCharged g y = star x * y := by
  change star ((↑(Unitary.toUnits g.2.2 ^ (6 : ℤ)) : ℂ) * x) *
    ((↑(Unitary.toUnits g.2.2 ^ (6 : ℤ)) : ℂ) * y) = _
  have hz : star (↑(Unitary.toUnits g.2.2 ^ (6 : ℤ)) : ℂ) *
      (↑(Unitary.toUnits g.2.2 ^ (6 : ℤ)) : ℂ) = 1 := (g.2.2 ^ (6 : ℤ)).prop.1
  rw [StarMul.star_mul]
  calc
    _ = (star (↑(Unitary.toUnits g.2.2 ^ (6 : ℤ)) : ℂ) *
        (↑(Unitary.toUnits g.2.2 ^ (6 : ℤ)) : ℂ)) * (star x * y) := by ring
    _ = _ := by rw [hz, one_mul]

end AASCKleinGordon.StructuralSM.GradedGauge
