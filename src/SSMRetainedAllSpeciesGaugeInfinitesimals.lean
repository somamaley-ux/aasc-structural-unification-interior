import SSMRetainedGaugeInfinitesimalMatrices
import SSMRetainedActualTorusInverseGroups

/-! Actual color/weak derivatives on EVERY member of the declared chiral load.
Inactive factors are proved inactive using their actual representations;
nonzero Q blocks alone are not identified with the whole representation. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

def speciesColorWeight : (f : ChiralSpecies) → ChiralGaugeIndex f → ℝ
  | .quarkDoublet,k => colorWeights k.1
  | .upConjugate,k => -colorWeights k
  | .downConjugate,k => -colorWeights k
  | .leptonDoublet,_ => 0
  | .chargedConjugate,_ => 0

def speciesWeakWeight : (f : ChiralSpecies) → ChiralGaugeIndex f → ℝ
  | .quarkDoublet,k => weakWeights k.2
  | .upConjugate,_ => 0
  | .downConjugate,_ => 0
  | .leptonDoublet,k => weakWeights k
  | .chargedConjugate,_ => 0

theorem actual_color_curve_species_coordinate (f : ChiralSpecies) (t : ℝ)
    (x : ChiralGaugeCarrier f) (k : ChiralGaugeIndex f) :
    chiralGaugeCoordinates f (chiralGaugeRepresentation f (colorTorus t,1,1) x) k =
      phaseValue (t*speciesColorWeight f k) * chiralGaugeCoordinates f x k := by
  cases f
  · exact actual_quark_color_torus_coordinate t x k.1 k.2
  · simpa only [speciesColorWeight,mul_neg,chiralGaugeCoordinates,chiralGaugeRepresentation] using
      actual_up_color_torus_coordinate t x k
  · simpa only [speciesColorWeight,mul_neg,chiralGaugeCoordinates,chiralGaugeRepresentation] using
      actual_down_color_torus_coordinate t x k
  · change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-3 : ℤ)) : ℂ) *
      (specialLinearAction 2 (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) x) k =
        phaseValue (t*0) * x k
    simp
  · change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (6 : ℤ)) : ℂ) • x =
      phaseValue (t*0) • x
    simp

theorem actual_weak_curve_species_coordinate (f : ChiralSpecies) (t : ℝ)
    (x : ChiralGaugeCarrier f) (k : ChiralGaugeIndex f) :
    chiralGaugeCoordinates f (chiralGaugeRepresentation f (1,weakTorus t,1) x) k =
      phaseValue (t*speciesWeakWeight f k) * chiralGaugeCoordinates f x k := by
  cases f
  · exact actual_quark_weak_torus_coordinate t x k.1 k.2
  · have identity : smUp (1,weakTorus t,1) = 1 := by
      apply LinearEquiv.ext
      intro y
      change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-4 : ℤ)) : ℂ) •
        contragredient (specialLinearAction 3 1) y = y
      simp
    change chiralGaugeCoordinates .upConjugate (smUp (1,weakTorus t,1) x) k = _
    rw [identity]
    simp [speciesWeakWeight]
  · have identity : smDown (1,weakTorus t,1) = 1 := by
      apply LinearEquiv.ext
      intro y
      change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (2 : ℤ)) : ℂ) •
        contragredient (specialLinearAction 3 1) y = y
      simp
    change chiralGaugeCoordinates .downConjugate (smDown (1,weakTorus t,1) x) k = _
    rw [identity]
    simp [speciesWeakWeight]
  · change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (-3 : ℤ)) : ℂ) *
      (specialLinearAction 2 (weakTorus t) x) k =
        phaseValue (t*weakWeights k) * x k
    simp only [one_zpow,map_one,Units.val_one,one_mul]
    rw [actual_weak_matrix_action]
    exact Matrix.mulVec_diagonal _ _ _
  · change (↑((Unitary.toUnits (1 : unitary ℂ)) ^ (6 : ℤ)) : ℂ) • x =
      phaseValue (t*0) • x
    simp

def actualColorInfinitesimal (f : ChiralSpecies) :
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ :=
  Matrix.diagonal (fun k => (speciesColorWeight f k : ℂ)*Complex.I)

def actualWeakInfinitesimal (f : ChiralSpecies) :
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ :=
  Matrix.diagonal (fun k => (speciesWeakWeight f k : ℂ)*Complex.I)

theorem actual_color_species_representation_derivative (f : ChiralSpecies)
    (x : ChiralGaugeCarrier f) (k : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => chiralGaugeCoordinates f
      (chiralGaugeRepresentation f (colorTorus t,1,1) x) k)
      (((speciesColorWeight f k : ℂ)*Complex.I)*chiralGaugeCoordinates f x k) 0 := by
  simp_rw [actual_color_curve_species_coordinate]
  exact (actual_weighted_phase_derivative (speciesColorWeight f k)).mul_const _

theorem actual_weak_species_representation_derivative (f : ChiralSpecies)
    (x : ChiralGaugeCarrier f) (k : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => chiralGaugeCoordinates f
      (chiralGaugeRepresentation f (1,weakTorus t,1) x) k)
      (((speciesWeakWeight f k : ℂ)*Complex.I)*chiralGaugeCoordinates f x k) 0 := by
  simp_rw [actual_weak_curve_species_coordinate]
  exact (actual_weighted_phase_derivative (speciesWeakWeight f k)).mul_const _

theorem actual_all_species_color_matrix_derivative (f : ChiralSpecies)
    (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f (colorTorus t,1,1) i j)
      (actualColorInfinitesimal f i j) 0 := by
  have h := actual_color_species_representation_derivative f
    ((chiralGaugeCoordinates f).symm (Pi.single j 1)) i
  simpa [actualChiralCoordinateMatrix,actualColorInfinitesimal,
    Matrix.diagonal,Pi.single_apply,eq_comm,mul_ite] using h

theorem actual_all_species_weak_matrix_derivative (f : ChiralSpecies)
    (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f (1,weakTorus t,1) i j)
      (actualWeakInfinitesimal f i j) 0 := by
  have h := actual_weak_species_representation_derivative f
    ((chiralGaugeCoordinates f).symm (Pi.single j 1)) i
  simpa [actualChiralCoordinateMatrix,actualWeakInfinitesimal,
    Matrix.diagonal,Pi.single_apply,eq_comm,mul_ite] using h

theorem actual_inverse_all_species_color_matrix_derivative (f : ChiralSpecies)
    (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f ((colorTorus t,1,1)⁻¹) i j)
      (-actualColorInfinitesimal f i j) 0 := by
  have h := (actual_all_species_color_matrix_derivative f i j).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  simpa only [Function.comp_def,Pi.neg_apply,id_eq,neg_smul,one_smul,
    Prod.inv_mk,inv_one,← actual_color_torus_negative_is_group_inverse] using h

theorem actual_inverse_all_species_weak_matrix_derivative (f : ChiralSpecies)
    (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f ((1,weakTorus t,1)⁻¹) i j)
      (-actualWeakInfinitesimal f i j) 0 := by
  have h := (actual_all_species_weak_matrix_derivative f i j).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  simpa only [Function.comp_def,Pi.neg_apply,id_eq,neg_smul,one_smul,
    Prod.inv_mk,inv_one,← actual_weak_torus_negative_is_group_inverse] using h

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
