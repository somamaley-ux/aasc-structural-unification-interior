import SSMRetainedGaugeTorusRepresentations

/-! Actual representation matrices along group curves, and their computed
entry derivatives. The inverse curve is explicit for pullback consumers.
This does not supply original admission, a Ward identity or a current law. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
open Matrix ActualGauge InvariantTrilinears GradedGauge GaugeFactorCommutant LocalLaw

def actualChiralCoordinateMatrix (f : ChiralSpecies) (g : SMGroup) :
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ :=
  fun i j => chiralGaugeCoordinates f (chiralGaugeRepresentation f g
    ((chiralGaugeCoordinates f).symm (Pi.single j 1))) i

def actualHyperchargeInfinitesimal (f : ChiralSpecies) :
    Matrix (ChiralGaugeIndex f) (ChiralGaugeIndex f) ℂ :=
  Matrix.diagonal (fun _ => (hypercharge f : ℂ)*Complex.I)

theorem actual_hypercharge_matrix_entry_derivative (f : ChiralSpecies)
    (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f (1,1,phase t) i j)
      (actualHyperchargeInfinitesimal f i j) 0 := by
  have h := actual_hypercharge_representation_derivative f
    ((chiralGaugeCoordinates f).symm (Pi.single j 1)) i
  simpa [actualChiralCoordinateMatrix,actualHyperchargeInfinitesimal,
    Matrix.diagonal,Pi.single_apply,eq_comm,mul_ite] using h

theorem actual_inverse_hypercharge_matrix_entry_derivative (f : ChiralSpecies)
    (i j : ChiralGaugeIndex f) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix f (1,1,phase (-t)) i j)
      (-actualHyperchargeInfinitesimal f i j) 0 := by
  simpa using (actual_hypercharge_matrix_entry_derivative f i j).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)

theorem actual_hypercharge_infinitesimal_nonzero (f : ChiralSpecies) :
    actualHyperchargeInfinitesimal f ≠ 0 := by
  intro zero
  have entry := congrFun (congrFun zero (chiralGaugeAnchor f)) (chiralGaugeAnchor f)
  cases f <;> norm_num [actualHyperchargeInfinitesimal,Matrix.diagonal,hypercharge,
    chiralGaugeAnchor] at entry

def actualQuarkColorInfinitesimal : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  Matrix.diagonal (fun i => (colorWeights i.1 : ℂ)*Complex.I)

def actualQuarkWeakInfinitesimal : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  Matrix.diagonal (fun i => (weakWeights i.2 : ℂ)*Complex.I)

theorem actual_quark_color_matrix_entry_derivative (i j : Fin 3 × Fin 2) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix .quarkDoublet
      (colorTorus t,1,1) i j) (actualQuarkColorInfinitesimal i j) 0 := by
  have h := actual_quark_color_representation_derivative
    (quarkCoordinates.symm (Pi.single j 1)) i.1 i.2
  simpa [actualChiralCoordinateMatrix,chiralGaugeCoordinates,chiralGaugeRepresentation,
    actualQuarkColorInfinitesimal,Matrix.diagonal,Pi.single_apply,eq_comm,mul_ite] using h

theorem actual_quark_weak_matrix_entry_derivative (i j : Fin 3 × Fin 2) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix .quarkDoublet
      (1,weakTorus t,1) i j) (actualQuarkWeakInfinitesimal i j) 0 := by
  have h := actual_quark_weak_representation_derivative
    (quarkCoordinates.symm (Pi.single j 1)) i.1 i.2
  simpa [actualChiralCoordinateMatrix,chiralGaugeCoordinates,chiralGaugeRepresentation,
    actualQuarkWeakInfinitesimal,Matrix.diagonal,Pi.single_apply,eq_comm,mul_ite] using h

theorem actual_inverse_quark_color_matrix_entry_derivative (i j : Fin 3 × Fin 2) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix .quarkDoublet
      (colorTorus (-t),1,1) i j) (-actualQuarkColorInfinitesimal i j) 0 := by
  simpa using (actual_quark_color_matrix_entry_derivative i j).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)

theorem actual_inverse_quark_weak_matrix_entry_derivative (i j : Fin 3 × Fin 2) :
    HasDerivAt (fun t : ℝ => actualChiralCoordinateMatrix .quarkDoublet
      (1,weakTorus (-t),1) i j) (-actualQuarkWeakInfinitesimal i j) 0 := by
  simpa using (actual_quark_weak_matrix_entry_derivative i j).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).neg) (by simp)

theorem actual_quark_color_infinitesimal_nonzero : actualQuarkColorInfinitesimal ≠ 0 := by
  intro zero
  have entry := congrFun (congrFun zero ((0,0):Fin 3 × Fin 2)) ((0,0):Fin 3 × Fin 2)
  norm_num [actualQuarkColorInfinitesimal,Matrix.diagonal,colorWeights] at entry

theorem actual_quark_weak_infinitesimal_nonzero : actualQuarkWeakInfinitesimal ≠ 0 := by
  intro zero
  have entry := congrFun (congrFun zero ((0,0):Fin 3 × Fin 2)) ((0,0):Fin 3 × Fin 2)
  norm_num [actualQuarkWeakInfinitesimal,Matrix.diagonal,weakWeights] at entry

end AASCKleinGordon.StructuralSM.RetainedSource.GaugeTori
