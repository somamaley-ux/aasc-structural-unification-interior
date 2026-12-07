import SSMRetainedAllSpeciesGaugeInfinitesimals

/-! Full finite coordinate formulas for the ACTUAL chiral representations.
These are derived on actual tensor/dual basis vectors before differentiating
arbitrary group-valued curves. No d-rho or covariance bridge is an input. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw
open scoped TensorProduct

theorem actual_quark_coordinate_basis (j : Fin 3 × Fin 2) :
    quarkCoordinates.symm (Pi.single j 1) =
      (Pi.single j.1 (1:ℂ) : Color) ⊗ₜ[ℂ] (Pi.single j.2 (1:ℂ) : Doublet) := by
  apply quarkCoordinates.injective
  rw [LinearEquiv.apply_symm_apply]
  rcases j with ⟨c,w⟩
  ext ⟨i,a⟩
  rw [quark_coordinates_pure]
  by_cases hc : i = c <;> by_cases hw : a = w <;> simp_all [Pi.single_apply]

theorem actual_dual_coordinate_basis_evaluation (j : Fin 3) (x : Color) :
    (dualCoordinates (Fin 3)).symm (Pi.single j 1) x = x j := by
  change (∑ k : Fin 3,(Pi.single j (1:ℂ) : Fin 3 → ℂ) k • LinearMap.proj k) x = x j
  simp

theorem actual_inverse_color_basis_coordinate
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    (specialLinearAction 3 U).symm (Pi.single i 1) j = star (U.val i j) := by
  have inverse : (specialLinearAction 3 U).symm = specialLinearAction 3 (U⁻¹) :=
    (map_inv (specialLinearAction 3) U).symm
  rw [inverse,actual_color_matrix_action]
  change (star U.val).mulVec (Pi.single i 1) j = star (U.val i j)
  rw [Matrix.mulVec_single_one]
  rfl

theorem actual_quark_full_coordinate_matrix (g : SMGroup) (i j : Fin 3 × Fin 2) :
    actualChiralCoordinateMatrix .quarkDoublet g i j =
      (g.2.2 : ℂ) * g.1.val i.1 j.1 * g.2.1.val i.2 j.2 := by
  change quarkCoordinates (smQuark g (quarkCoordinates.symm (Pi.single j 1))) i = _
  rw [actual_quark_coordinate_basis]
  simp only [smQuark,MonoidHom.comp_apply,ambientInclusion,quark_pure_tensor,
    map_smul,Pi.smul_apply,smul_eq_mul]
  rw [quark_coordinates_pure]
  change (g.2.2:ℂ) * (specialLinearAction 3 g.1 (Pi.single j.1 1) i.1 *
    specialLinearAction 2 g.2.1 (Pi.single j.2 1) i.2) = _
  rw [actual_color_matrix_action,actual_weak_matrix_action]
  simp [mul_assoc]

theorem actual_up_full_coordinate_matrix (g : SMGroup) (i j : Fin 3) :
    actualChiralCoordinateMatrix .upConjugate g i j =
      (g.2.2 : ℂ)^(-4:ℤ) * star (g.1.val i j) := by
  change dualCoordinates (Fin 3) (smUp g ((dualCoordinates (Fin 3)).symm (Pi.single j 1))) i = _
  rw [dual_coordinates_apply]
  change (↑((Unitary.toUnits g.2.2)^(-4:ℤ)):ℂ) *
    (dualCoordinates (Fin 3)).symm (Pi.single j 1)
      ((specialLinearAction 3 g.1).symm (Pi.single i 1)) = _
  rw [actual_dual_coordinate_basis_evaluation,actual_inverse_color_basis_coordinate]
  simp

theorem actual_down_full_coordinate_matrix (g : SMGroup) (i j : Fin 3) :
    actualChiralCoordinateMatrix .downConjugate g i j =
      (g.2.2 : ℂ)^(2:ℤ) * star (g.1.val i j) := by
  change dualCoordinates (Fin 3) (smDown g ((dualCoordinates (Fin 3)).symm (Pi.single j 1))) i = _
  rw [dual_coordinates_apply]
  change (↑((Unitary.toUnits g.2.2)^(2:ℤ)):ℂ) *
    (dualCoordinates (Fin 3)).symm (Pi.single j 1)
      ((specialLinearAction 3 g.1).symm (Pi.single i 1)) = _
  rw [actual_dual_coordinate_basis_evaluation,actual_inverse_color_basis_coordinate]
  simp

theorem actual_lepton_full_coordinate_matrix (g : SMGroup) (i j : Fin 2) :
    actualChiralCoordinateMatrix .leptonDoublet g i j =
      (g.2.2 : ℂ)^(-3:ℤ) * g.2.1.val i j := by
  change (↑((Unitary.toUnits g.2.2)^(-3:ℤ)):ℂ) *
    (specialLinearAction 2 g.2.1 (Pi.single j 1)) i = _
  rw [actual_weak_matrix_action,Matrix.mulVec_single_one]
  simp

theorem actual_charged_full_coordinate_matrix (g : SMGroup) (i j : Unit) :
    actualChiralCoordinateMatrix .chargedConjugate g i j = (g.2.2 : ℂ)^(6:ℤ) := by
  cases i
  cases j
  change (↑((Unitary.toUnits g.2.2)^(6:ℤ)):ℂ) * 1 = _
  simp

def explicitGaugeCoordinateMatrix : (f : ChiralSpecies) → SMGroup →
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ
  | .quarkDoublet,g => fun i j => (g.2.2:ℂ) * g.1.val i.1 j.1 * g.2.1.val i.2 j.2
  | .upConjugate,g => fun i j => (g.2.2:ℂ)^(-4:ℤ) * star (g.1.val i j)
  | .downConjugate,g => fun i j => (g.2.2:ℂ)^(2:ℤ) * star (g.1.val i j)
  | .leptonDoublet,g => fun i j => (g.2.2:ℂ)^(-3:ℤ) * g.2.1.val i j
  | .chargedConjugate,g => fun _ _ => (g.2.2:ℂ)^(6:ℤ)

theorem actual_full_gauge_coordinate_matrix (f : ChiralSpecies) (g : SMGroup) :
    actualChiralCoordinateMatrix f g = explicitGaugeCoordinateMatrix f g := by
  cases f <;> ext i j
  · exact actual_quark_full_coordinate_matrix g i j
  · exact actual_up_full_coordinate_matrix g i j
  · exact actual_down_full_coordinate_matrix g i j
  · exact actual_lepton_full_coordinate_matrix g i j
  · exact actual_charged_full_coordinate_matrix g i j

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
