import SSMGradedGaugeComponents
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

/-! Actual Riesz/contragredient coordinate calculation.  The generic lemma is
applied later to the constructed unitary physical components; it does not
receive invariance of a charged or neutral polynomial as an assumption. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge

open Matrix
open scoped BigOperators
universe u

def standardHermitian {K : Type u} [Fintype K] (x y : K → ℂ) : ℂ :=
  ∑ k, star (x k) * y k

theorem inverse_dual_coordinates_apply (K : Type u) [Fintype K]
    (x y : K → ℂ) : (dualCoordinates K).symm x y = ∑ k, x k * y k := by
  classical
  simp [dualCoordinates, LinearMap.sum_apply, smul_eq_mul]

theorem coordinate_dual_of_actual_hermitian_preservation
    {G : Type*} [Group G] (K : Type u) [Fintype K]
    (ρ : G →* ((K → ℂ) ≃ₗ[ℂ] (K → ℂ))) (g : G)
    (preserves : ∀ x y, standardHermitian (ρ g x) (ρ g y) = standardHermitian x y)
    (x : K → ℂ) :
    coordinateDualRepresentation K ρ g (fun k => star (x k)) =
      fun k => star (ρ g x k) := by
  classical
  ext k
  change dualCoordinates K
      (ActualGauge.contragredient (ρ g) ((dualCoordinates K).symm (fun k => star (x k)))) k = _
  rw [dual_coordinates_apply]
  change ((dualCoordinates K).symm (fun k => star (x k)))
    ((ρ g).symm (Pi.single k 1)) = _
  rw [inverse_dual_coordinates_apply]
  have hp := preserves x ((ρ g).symm (Pi.single k 1))
  simpa [standardHermitian, Pi.single_apply] using hp.symm

theorem actual_unitary_preserves_standardHermitian
    {K : Type u} [Fintype K] [DecidableEq K]
    (U : unitary (Matrix K K ℂ)) (x y : K → ℂ) :
    standardHermitian ((U : Matrix K K ℂ) *ᵥ x) ((U : Matrix K K ℂ) *ᵥ y) =
      standardHermitian x y := by
  change star ((U : Matrix K K ℂ) *ᵥ x) ⬝ᵥ ((U : Matrix K K ℂ) *ᵥ y) = star x ⬝ᵥ y
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  rw [← Matrix.star_eq_conjTranspose, U.prop.1]
  simp

end AASCKleinGordon.StructuralSM.GradedGauge
